//! `O(w log w)` piecewise and push-mode pairwise disjointness verification
//! across sorted intervals, common-modulus residues, symbolic split domains,
//! exclusive `if`/`match` arms, and `#assertEmpty` UTVPI fallback (`design/03-04 §4.6`).

use zed_ds::radix_sort_by_u64;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::gen_check::disjoint_cross::{
    check_cross_modulus_residues, check_interval_vs_residue, check_symbolic_splits,
    check_symbolic_vs_residue,
};

/// Exclusive control-flow branch guard `(branch_site_id, arm_index)`.
/// Pieces with the same `branch_id` and distinct `arm_idx` are mutually exclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExclusiveArm {
    /// Identifier of the enclosing `if` or `match` expression.
    pub branch_id: u32,
    /// Arm index (`0` = `then`, `1` = `else`, or `match` arm index).
    pub arm_idx: u32,
}

/// Target domain descriptor of one piecewise equation or push-mode write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PiecewiseDomain {
    /// Concrete inclusive integer interval `[lo, hi]` (e.g. `0..<4` -> `[0, 3]`).
    Interval {
        /// Inclusive lower bound.
        lo: i64,
        /// Inclusive upper bound.
        hi: i64,
        /// Source span of the piece or write.
        span: Span,
        /// Optional enclosing exclusive branch arm.
        arm: Option<ExclusiveArm>,
    },
    /// Residue class `k ≡ rem (mod modulus)` (`modulus > 0`, `0 <= rem < modulus`),
    /// optionally bounded to `[lo, hi]`.
    Residue {
        /// Positive modulus (`>= 2`).
        modulus: i64,
        /// Normalized remainder in `0..modulus`.
        rem: i64,
        /// Optional inclusive lower bound.
        lo: Option<i64>,
        /// Optional inclusive upper bound.
        hi: Option<i64>,
        /// Source span of the piece or write.
        span: Span,
        /// Optional enclosing exclusive branch arm.
        arm: Option<ExclusiveArm>,
    },
    /// Symbolic split interval `[lo_sym + lo_off, hi_sym + hi_off]` where
    /// `None` represents constant `0` (e.g. `0..<warm` vs `warm..<n`).
    SymbolicSplit {
        /// Lower-bound base symbol (`None` for constant offset).
        lo_sym: Option<SymId>,
        /// Constant additive offset on lower bound.
        lo_off: i64,
        /// Upper-bound base symbol (`None` for constant offset).
        hi_sym: Option<SymId>,
        /// Constant additive offset on upper bound (inclusive).
        hi_off: i64,
        /// Source span of the piece or write.
        span: Span,
        /// Optional enclosing exclusive branch arm.
        arm: Option<ExclusiveArm>,
    },
    /// General expression domain requiring `#assertEmpty` fallback unless
    /// separated by exclusive `if`/`match` arms.
    Arbitrary {
        /// Source span of the piece or write.
        span: Span,
        /// Optional enclosing exclusive branch arm.
        arm: Option<ExclusiveArm>,
    },
}

/// Concrete collision between two overlapping pieces/writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PiecewiseCollision {
    /// Source span of the first colliding writer.
    pub first_span: Span,
    /// Source span of the second colliding writer.
    pub second_span: Span,
    /// Optional concrete witness index proving overlap.
    pub witness: Option<i64>,
}

/// Outcome of pairwise disjointness analysis across all writers to a family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisjointnessProof {
    /// Multiple writers are explicitly arbitrated by `with reducer(...)`.
    ArbitratedByReducer,
    /// All writers were proved pairwise disjoint in `O(w log w)`.
    Disjoint,
    /// No static collision found, but general pieces require `#assertEmpty` obligations.
    RequiresAssertEmpty(Vec<(Span, Span)>),
    /// At least one pair of writers overlaps (compile error).
    Collision(Vec<PiecewiseCollision>),
}

#[derive(Clone, Copy)]
pub(crate) struct ResidueEntry {
    pub(crate) rem: i64,
    pub(crate) lo: i64,
    pub(crate) hi: i64,
    pub(crate) span: Span,
    pub(crate) arm: Option<ExclusiveArm>,
}

#[derive(Clone, Copy)]
pub(crate) struct SymEntry {
    pub(crate) lo_sym: Option<SymId>,
    pub(crate) lo_off: i64,
    pub(crate) hi_sym: Option<SymId>,
    pub(crate) hi_off: i64,
    pub(crate) span: Span,
    pub(crate) arm: Option<ExclusiveArm>,
}

/// Verifies pairwise disjointness of `w` piecewise/push target domains in
/// `O(w log w)` time (intervals, common- and cross-modulus residues, symbolic
/// splits, exclusive arms, or `#assertEmpty` fallback).
#[must_use]
pub fn check_piecewise_disjointness(
    pieces: &[PiecewiseDomain],
    has_reducer: bool,
) -> DisjointnessProof {
    if has_reducer {
        return DisjointnessProof::ArbitratedByReducer;
    }
    if pieces.len() < 2 {
        return DisjointnessProof::Disjoint;
    }
    let mut intervals: Vec<(i64, i64, Span, Option<ExclusiveArm>)> = Vec::new();
    let mut residues: FastHashMap<i64, Vec<ResidueEntry>> = FastHashMap::default();
    let mut symbolics: Vec<SymEntry> = Vec::new();
    let mut arbitraries: Vec<(Span, Option<ExclusiveArm>)> = Vec::new();

    partition_pieces(
        pieces,
        &mut intervals,
        &mut residues,
        &mut symbolics,
        &mut arbitraries,
    );

    let mut collisions = Vec::new();
    sweep_intervals(&mut intervals, &mut collisions);
    sweep_residues(&mut residues, &mut collisions);
    check_cross_modulus_residues(&residues, &mut collisions);
    check_interval_vs_residue(&intervals, &residues, &mut collisions);
    check_symbolic_splits(&symbolics, &intervals, &mut collisions);

    if !collisions.is_empty() {
        return DisjointnessProof::Collision(collisions);
    }
    let mut obligations =
        collect_arbitrary_obligations(&arbitraries, &intervals, &residues, &symbolics);
    check_symbolic_vs_residue(&symbolics, &residues, &mut obligations);
    if !obligations.is_empty() {
        return DisjointnessProof::RequiresAssertEmpty(obligations);
    }
    DisjointnessProof::Disjoint
}

fn partition_pieces(
    pieces: &[PiecewiseDomain],
    intervals: &mut Vec<(i64, i64, Span, Option<ExclusiveArm>)>,
    residues: &mut FastHashMap<i64, Vec<ResidueEntry>>,
    symbolics: &mut Vec<SymEntry>,
    arbitraries: &mut Vec<(Span, Option<ExclusiveArm>)>,
) {
    for piece in pieces {
        match *piece {
            PiecewiseDomain::Interval { lo, hi, span, arm } if lo <= hi => {
                intervals.push((lo, hi, span, arm));
            }
            PiecewiseDomain::Interval { .. } => {}
            PiecewiseDomain::Residue {
                modulus,
                rem,
                lo,
                hi,
                span,
                arm,
            } if modulus > 0 => {
                let norm_rem = rem.rem_euclid(modulus);
                let eff_lo = lo.unwrap_or(i64::MIN);
                let eff_hi = hi.unwrap_or(i64::MAX);
                if ceil_congruent_i128(eff_lo, norm_rem, modulus)
                    .is_some_and(|first| first <= i128::from(eff_hi))
                {
                    residues.entry(modulus).or_default().push(ResidueEntry {
                        rem: norm_rem,
                        lo: eff_lo,
                        hi: eff_hi,
                        span,
                        arm,
                    });
                }
            }
            PiecewiseDomain::Residue { span, arm, .. }
            | PiecewiseDomain::Arbitrary { span, arm } => arbitraries.push((span, arm)),
            PiecewiseDomain::SymbolicSplit {
                lo_sym,
                lo_off,
                hi_sym,
                hi_off,
                span,
                arm,
            } => symbolics.push(SymEntry {
                lo_sym,
                lo_off,
                hi_sym,
                hi_off,
                span,
                arm,
            }),
        }
    }
}

pub(crate) fn arms_exclusive(a: Option<ExclusiveArm>, b: Option<ExclusiveArm>) -> bool {
    matches!((a, b), (Some(x), Some(y)) if x.branch_id == y.branch_id && x.arm_idx != y.arm_idx)
}

fn sweep_intervals(
    intervals: &mut [(i64, i64, Span, Option<ExclusiveArm>)],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if intervals.len() < 2 {
        return;
    }
    // Exact tie-breaking equivalence (`A(x) == B(x)`, `RUST_STANDARDS.md` Rule 15):
    // `bias_i64(v) = (v as u64) ^ (1 << 63)` is a strictly monotone bijection
    // `i64 -> u64`. Two passes of stable `zed_ds::radix_sort_by_u64` on `hi` then
    // `lo` produce the exact same permutation as stable `sort_by_key` on `(lo, hi)`.
    if intervals.len() >= 256 {
        radix_sort_by_u64(intervals, |x| bias_i64(x.1));
        radix_sort_by_u64(intervals, |x| bias_i64(x.0));
    } else {
        intervals.sort_by_key(|&(lo, hi, _, _)| (lo, hi));
    }
    let mut active: Vec<(i64, i64, Span, Option<ExclusiveArm>)> = vec![intervals[0]];
    for &(lo, hi, span, arm) in intervals.iter().skip(1) {
        active.retain(|a| a.1 >= lo);
        for &a in &active {
            if !arms_exclusive(a.3, arm) {
                collisions.push(PiecewiseCollision {
                    first_span: a.2,
                    second_span: span,
                    witness: Some(lo),
                });
            }
        }
        if let Some(slot) = active.iter_mut().find(|a| a.3 == arm) {
            if hi > slot.1 {
                *slot = (lo, hi, span, arm);
            }
        } else {
            active.push((lo, hi, span, arm));
        }
    }
}

fn sweep_residues(
    by_mod: &mut FastHashMap<i64, Vec<ResidueEntry>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut mods: Vec<i64> = by_mod.keys().copied().collect();
    mods.sort_unstable();
    for m in mods {
        let Some(entries) = by_mod.get_mut(&m) else {
            continue;
        };
        if entries.len() < 2 {
            continue;
        }
        // Exact tie-breaking equivalence (`A(x) == B(x)`): three passes of stable
        // `radix_sort_by_u64` on `hi`, `lo`, then `rem` match stable `sort_by_key`
        // on `(rem, lo, hi)` identically across all inputs.
        if entries.len() >= 256 {
            radix_sort_by_u64(entries, |e| bias_i64(e.hi));
            radix_sort_by_u64(entries, |e| bias_i64(e.lo));
            radix_sort_by_u64(entries, |e| bias_i64(e.rem));
        } else {
            entries.sort_by_key(|e| (e.rem, e.lo, e.hi));
        }
        let mut active: Vec<ResidueEntry> = vec![entries[0]];
        for &cur in entries.iter().skip(1) {
            active.retain(|a| a.rem == cur.rem && a.hi >= cur.lo);
            for &a in &active {
                if arms_exclusive(a.arm, cur.arm) {
                    continue;
                }
                let ilo = a.lo.max(cur.lo);
                let ihi = a.hi.min(cur.hi);
                if let Some(first) = ceil_congruent_i128(ilo, cur.rem, m)
                    && first <= i128::from(ihi)
                {
                    collisions.push(PiecewiseCollision {
                        first_span: a.span,
                        second_span: cur.span,
                        witness: i64::try_from(first).ok(),
                    });
                }
            }
            if let Some(slot) = active.iter_mut().find(|a| a.arm == cur.arm) {
                if cur.hi > slot.hi {
                    *slot = cur;
                }
            } else {
                active.push(cur);
            }
        }
    }
}

#[inline]
const fn bias_i64(v: i64) -> u64 {
    v.cast_unsigned() ^ (1u64 << 63)
}

fn ceil_congruent_i128(lo: i64, rem: i64, modulus: i64) -> Option<i128> {
    if modulus <= 0 {
        return None;
    }
    let lo128 = i128::from(lo);
    let m128 = i128::from(modulus);
    let r128 = i128::from(rem).rem_euclid(m128);
    let delta = (r128 - lo128.rem_euclid(m128)).rem_euclid(m128);
    Some(lo128 + delta)
}

fn collect_arbitrary_obligations(
    arbitraries: &[(Span, Option<ExclusiveArm>)],
    intervals: &[(i64, i64, Span, Option<ExclusiveArm>)],
    residues: &FastHashMap<i64, Vec<ResidueEntry>>,
    symbolics: &[SymEntry],
) -> Vec<(Span, Span)> {
    let mut out = Vec::new();
    for (i, &(sa, aa)) in arbitraries.iter().enumerate() {
        for &(sb, ab) in arbitraries.iter().skip(i + 1) {
            if !arms_exclusive(aa, ab) {
                out.push((sa, sb));
            }
        }
        for &(_, _, sb, ab) in intervals {
            if !arms_exclusive(aa, ab) {
                out.push((sa, sb));
            }
        }
        for entries in residues.values() {
            for e in entries {
                if !arms_exclusive(aa, e.arm) {
                    out.push((sa, e.span));
                }
            }
        }
        for e in symbolics {
            if !arms_exclusive(aa, e.arm) {
                out.push((sa, e.span));
            }
        }
    }
    out
}

/// Checks multi-dimensional piecewise disjointness for the latest piece against
/// prior pieces of the same family (disjoint whenever at least one axis is
/// statically proved disjoint).
pub(crate) fn check_multi_dim_piecewise_disjointness(
    pieces: &[Vec<PiecewiseDomain>],
) -> DisjointnessProof {
    let Some(new_piece) = pieces.last() else {
        return DisjointnessProof::Disjoint;
    };
    let mut collisions = Vec::new();
    let mut obligations = Vec::new();
    for prev in &pieces[..pieces.len().saturating_sub(1)] {
        let dims = prev.len().min(new_piece.len());
        let mut any_disjoint = false;
        let mut first_col = None;
        let mut first_ob = None;
        for d in 0..dims {
            match check_piecewise_disjointness(&[prev[d], new_piece[d]], false) {
                DisjointnessProof::Disjoint | DisjointnessProof::ArbitratedByReducer => {
                    any_disjoint = true;
                    break;
                }
                DisjointnessProof::Collision(cols) => {
                    if first_col.is_none() {
                        first_col = cols.into_iter().next();
                    }
                }
                DisjointnessProof::RequiresAssertEmpty(obs) => {
                    if first_ob.is_none() {
                        first_ob = obs.into_iter().next();
                    }
                }
            }
        }
        if !any_disjoint {
            if let Some(c) = first_col {
                collisions.push(c);
            } else if let Some(ob) = first_ob {
                obligations.push(ob);
            }
        }
    }
    if !collisions.is_empty() {
        DisjointnessProof::Collision(collisions)
    } else if !obligations.is_empty() {
        DisjointnessProof::RequiresAssertEmpty(obligations)
    } else {
        DisjointnessProof::Disjoint
    }
}
