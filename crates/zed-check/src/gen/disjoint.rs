//! `O(w log w)` piecewise and push-mode pairwise disjointness verification
//! across sorted intervals, common-modulus residues, symbolic split domains,
//! exclusive `if`/`match` arms, and `#assertEmpty` UTVPI fallback (`design/03-04 §4.6`).

use zed_ds::radix_sort_by_u64;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::gen_check::disjoint_cross::{
    ArmHorizon, check_cross_modulus_residues, check_interval_vs_residue, check_symbolic_splits,
    check_symbolic_vs_residue,
};

/// Diagnostic code: piecewise writer domains could not be statically proved disjoint
/// and no `with reducer(...)` arbitration was declared (`design/03-04 §4.6`).
pub const E_GEN_UNPROVED_DISJOINTNESS: &str = "E_GEN_UNPROVED_DISJOINTNESS";

pub use crate::gen_check::disjoint_cross::branch_paths_exclusive;

/// Piecewise or push-mode writer paired with its full enclosing ancestor
/// `if`/`match` branch path (outermost to innermost).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PiecewiseWriter<'a> {
    /// Target key domain of this writer.
    pub domain: PiecewiseDomain,
    /// Ancestor branch-arm path guarding this writer (`&[]` if unconditional).
    pub branch_path: &'a [ExclusiveArm],
}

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
pub(crate) struct ResidueEntry<'a> {
    pub(crate) rem: i64,
    pub(crate) lo: i64,
    pub(crate) hi: i64,
    pub(crate) span: Span,
    pub(crate) path: &'a [ExclusiveArm],
}

#[derive(Clone, Copy)]
pub(crate) struct SymEntry<'a> {
    pub(crate) lo_sym: Option<SymId>,
    pub(crate) lo_off: i64,
    pub(crate) hi_sym: Option<SymId>,
    pub(crate) hi_off: i64,
    pub(crate) span: Span,
    pub(crate) path: &'a [ExclusiveArm],
}

/// Verifies pairwise disjointness of `w` piecewise/push target domains in
/// `O(w log w)` time (intervals, common- and cross-modulus residues, symbolic
/// splits, exclusive arms, or `#assertEmpty` fallback).
#[must_use]
pub fn check_piecewise_disjointness(
    pieces: &[PiecewiseDomain],
    has_reducer: bool,
) -> DisjointnessProof {
    let arms: Vec<Option<[ExclusiveArm; 1]>> = pieces
        .iter()
        .map(|p| piece_single_arm(*p).map(|a| [a]))
        .collect();
    let writers: Vec<PiecewiseWriter<'_>> = pieces
        .iter()
        .zip(&arms)
        .map(|(&domain, arm_opt)| PiecewiseWriter {
            domain,
            branch_path: arm_opt.as_ref().map_or(&[], |a| a.as_slice()),
        })
        .collect();
    check_piecewise_disjointness_paths(&writers, has_reducer)
}

/// Verifies pairwise disjointness of `w` writers guarded by full ancestor
/// `if`/`match` branch paths (`&[ExclusiveArm]`) in `O(w * (log w + depth))`.
#[must_use]
pub fn check_piecewise_disjointness_paths(
    writers: &[PiecewiseWriter<'_>],
    has_reducer: bool,
) -> DisjointnessProof {
    if has_reducer {
        return DisjointnessProof::ArbitratedByReducer;
    }
    if writers.len() < 2 {
        return DisjointnessProof::Disjoint;
    }
    let mut intervals: Vec<(i64, i64, Span, &[ExclusiveArm])> = Vec::new();
    let mut residues: FastHashMap<i64, Vec<ResidueEntry<'_>>> = FastHashMap::default();
    let mut symbolics: Vec<SymEntry<'_>> = Vec::new();
    let mut arbitraries: Vec<(Span, &[ExclusiveArm])> = Vec::new();

    partition_writers(
        writers,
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

const fn piece_single_arm(p: PiecewiseDomain) -> Option<ExclusiveArm> {
    match p {
        PiecewiseDomain::Interval { arm, .. }
        | PiecewiseDomain::Residue { arm, .. }
        | PiecewiseDomain::SymbolicSplit { arm, .. }
        | PiecewiseDomain::Arbitrary { arm, .. } => arm,
    }
}

fn partition_writers<'a>(
    writers: &[PiecewiseWriter<'a>],
    intervals: &mut Vec<(i64, i64, Span, &'a [ExclusiveArm])>,
    residues: &mut FastHashMap<i64, Vec<ResidueEntry<'a>>>,
    symbolics: &mut Vec<SymEntry<'a>>,
    arbitraries: &mut Vec<(Span, &'a [ExclusiveArm])>,
) {
    for w in writers {
        let path = w.branch_path;
        match w.domain {
            PiecewiseDomain::Interval { lo, hi, span, .. } if lo <= hi => {
                intervals.push((lo, hi, span, path));
            }
            PiecewiseDomain::Interval { .. } => {}
            PiecewiseDomain::Residue {
                modulus,
                rem,
                lo,
                hi,
                span,
                ..
            } if modulus > 0 => {
                let norm_rem = rem.rem_euclid(modulus);
                let eff_lo = lo.unwrap_or(i64::MIN);
                let eff_hi = hi.unwrap_or(i64::MAX);
                let first = ceil_congruent_i128(eff_lo, norm_rem, modulus);
                let last = floor_congruent_i128(eff_hi, norm_rem, modulus);
                if first <= last
                    && let (Ok(snap_lo), Ok(snap_hi)) = (i64::try_from(first), i64::try_from(last))
                {
                    residues.entry(modulus).or_default().push(ResidueEntry {
                        rem: norm_rem,
                        lo: snap_lo,
                        hi: snap_hi,
                        span,
                        path,
                    });
                }
            }
            PiecewiseDomain::Residue { span, .. } | PiecewiseDomain::Arbitrary { span, .. } => {
                arbitraries.push((span, path));
            }
            PiecewiseDomain::SymbolicSplit {
                lo_sym,
                lo_off,
                hi_sym,
                hi_off,
                span,
                ..
            } => symbolics.push(SymEntry {
                lo_sym,
                lo_off,
                hi_sym,
                hi_off,
                span,
                path,
            }),
        }
    }
}

fn sweep_intervals(
    intervals: &mut [(i64, i64, Span, &[ExclusiveArm])],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if intervals.len() < 2 {
        return;
    }
    if intervals.len() >= 256 {
        radix_sort_by_u64(intervals, |x| bias_i64(x.1));
        radix_sort_by_u64(intervals, |x| bias_i64(x.0));
    } else {
        intervals.sort_by_key(|&(lo, hi, _, _)| (lo, hi));
    }
    let mut horizon = ArmHorizon::default();
    horizon.insert(
        intervals[0].3,
        i128::from(intervals[0].1),
        0,
        intervals[0].2,
    );
    for (idx, &(lo, hi, span, path)) in intervals.iter().enumerate().skip(1) {
        if let Some((_, first_span)) = horizon.find_conflict(i128::from(lo), path) {
            collisions.push(PiecewiseCollision {
                first_span,
                second_span: span,
                witness: Some(lo),
            });
        }
        horizon.insert(path, i128::from(hi), idx, span);
    }
}

fn sweep_residues(
    by_mod: &mut FastHashMap<i64, Vec<ResidueEntry<'_>>>,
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
        if entries.len() >= 256 {
            radix_sort_by_u64(entries, |e| bias_i64(e.hi));
            radix_sort_by_u64(entries, |e| bias_i64(e.lo));
            radix_sort_by_u64(entries, |e| bias_i64(e.rem));
        } else {
            entries.sort_by_key(|e| (e.rem, e.lo, e.hi));
        }
        let mut cur_rem = entries[0].rem;
        let mut horizon = ArmHorizon::default();
        horizon.insert(
            entries[0].path,
            i128::from(entries[0].hi),
            0,
            entries[0].span,
        );
        for (idx, &cur) in entries.iter().enumerate().skip(1) {
            if cur.rem != cur_rem {
                cur_rem = cur.rem;
                horizon = ArmHorizon::default();
            } else if let Some((_, first_span)) =
                horizon.find_conflict(i128::from(cur.lo), cur.path)
            {
                // Endpoints are snapped to congruent residues (`lo ≡ hi ≡ cur.rem (mod m)`),
                // so `a.lo <= cur.lo <= a.hi` guarantees `cur.lo` is a concrete witness.
                collisions.push(PiecewiseCollision {
                    first_span,
                    second_span: cur.span,
                    witness: Some(cur.lo),
                });
            }
            horizon.insert(cur.path, i128::from(cur.hi), idx, cur.span);
        }
    }
}

#[inline]
const fn bias_i64(v: i64) -> u64 {
    v.cast_unsigned() ^ (1u64 << 63)
}

fn ceil_congruent_i128(lo: i64, rem: i64, modulus: i64) -> i128 {
    let lo128 = i128::from(lo);
    let m128 = i128::from(modulus);
    let r128 = i128::from(rem).rem_euclid(m128);
    let delta = (r128 - lo128.rem_euclid(m128)).rem_euclid(m128);
    lo128 + delta
}

fn floor_congruent_i128(hi: i64, rem: i64, modulus: i64) -> i128 {
    let hi128 = i128::from(hi);
    let m128 = i128::from(modulus);
    let r128 = i128::from(rem).rem_euclid(m128);
    let delta = (hi128.rem_euclid(m128) - r128).rem_euclid(m128);
    hi128 - delta
}

fn collect_arbitrary_obligations(
    arbitraries: &[(Span, &[ExclusiveArm])],
    intervals: &[(i64, i64, Span, &[ExclusiveArm])],
    residues: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    symbolics: &[SymEntry<'_>],
) -> Vec<(Span, Span)> {
    if arbitraries.is_empty() {
        return Vec::new();
    }
    let mut iv_h = ArmHorizon::default();
    for (i, &(_, _, sb, pb)) in intervals.iter().enumerate() {
        iv_h.insert(pb, 1, i, sb);
    }
    let mut res_h = ArmHorizon::default();
    let mut mods: Vec<i64> = residues.keys().copied().collect();
    mods.sort_unstable();
    let mut ridx = 0usize;
    for m in mods {
        if let Some(entries) = residues.get(&m) {
            for e in entries {
                res_h.insert(e.path, 1, ridx, e.span);
                ridx += 1;
            }
        }
    }
    let mut sym_h = ArmHorizon::default();
    for (i, e) in symbolics.iter().enumerate() {
        sym_h.insert(e.path, 1, i, e.span);
    }
    let mut arb_h = ArmHorizon::default();
    let mut out = Vec::new();
    for (i, &(sa, pa)) in arbitraries.iter().enumerate() {
        if let Some((_, sb)) = arb_h.find_conflict(0, pa) {
            out.push((sb, sa));
        }
        if let Some((_, sb)) = iv_h.find_conflict(0, pa) {
            out.push((sa, sb));
        }
        if let Some((_, sb)) = res_h.find_conflict(0, pa) {
            out.push((sa, sb));
        }
        if let Some((_, sb)) = sym_h.find_conflict(0, pa) {
            out.push((sa, sb));
        }
        arb_h.insert(pa, 1, i, sa);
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
