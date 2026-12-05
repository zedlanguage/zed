//! `O(w log w)` interval-vs-residue modular sweep (wide interval horizon +
//! narrow modular segment tree) and bounded modulus-diversity fail-closed guard
//! backing [`super::disjoint_cross`] (`R4-R3-U5a`, `R5-U6`).

use zed_hash::FastHashMap;
use zed_span::Span;

use crate::gen_check::disjoint::{ExclusiveArm, PiecewiseCollision, ResidueEntry};

use super::check_cross_modulus_residues;
use super::disjoint_horizon::{ArmHorizon, first_congruent_in_range};

/// Maximum number of distinct residue moduli checked exactly before failing
/// closed to `#assertEmpty` obligations in `O(w)` (`R4-R3-U5a` / `R5-U6` Q4).
pub(crate) const MAX_DISTINCT_MODULI: usize = 16;

type IntervalItem<'a> = (i64, i64, Span, &'a [ExclusiveArm]);

struct NarrowPiece<'a> {
    q: i128,
    r_lo: i64,
    r_hi: i64,
    base_lo: i128,
    span: Span,
    path: &'a [ExclusiveArm],
    iv_idx: usize,
}

/// Checks cross-modulus residues and interval-vs-residue disjointness in
/// `O(w log w)` under a unified bounded modulus-diversity guard.
pub(crate) fn check_residue_moduli_guarded(
    intervals: &[IntervalItem<'_>],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    collisions: &mut Vec<PiecewiseCollision>,
    obligations: &mut Vec<(Span, Span)>,
) {
    if by_mod.is_empty() {
        return;
    }
    if by_mod.len() > MAX_DISTINCT_MODULI {
        emit_modulus_diversity_obligations(intervals, by_mod, obligations);
        return;
    }
    check_cross_modulus_residues(by_mod, collisions);
    check_interval_vs_residue_fast(intervals, by_mod, collisions);
}

fn emit_modulus_diversity_obligations(
    intervals: &[IntervalItem<'_>],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    obligations: &mut Vec<(Span, Span)>,
) {
    let mut mods: Vec<i64> = by_mod.keys().copied().collect();
    mods.sort_unstable();

    let mut iv_h = ArmHorizon::default();
    for (idx, &(_, _, ispan, ipath)) in intervals.iter().enumerate() {
        iv_h.insert(ipath, 1, idx, ispan);
    }

    let mut cross_mod = ArmHorizon::default();
    let mut ridx = 0usize;
    for m in mods {
        let Some(entries) = by_mod.get(&m) else {
            continue;
        };
        for &re in entries {
            if let Some((_, other_span)) = cross_mod.find_conflict(0, re.path) {
                obligations.push((other_span, re.span));
            }
            if !intervals.is_empty()
                && let Some((_, ispan)) = iv_h.find_conflict(0, re.path)
            {
                obligations.push((ispan, re.span));
            }
        }
        for &re in entries {
            cross_mod.insert(re.path, 1, ridx, re.span);
            ridx += 1;
        }
    }
}

fn check_interval_vs_residue_fast(
    intervals: &[IntervalItem<'_>],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if intervals.is_empty() || by_mod.is_empty() {
        return;
    }
    let mut mods: Vec<i64> = by_mod.keys().copied().collect();
    mods.sort_unstable();
    for m in mods {
        let Some(entries) = by_mod.get(&m) else {
            continue;
        };
        let m128 = i128::from(m);
        let mut wide: Vec<IntervalItem<'_>> = Vec::new();
        let mut narrow: Vec<NarrowPiece<'_>> = Vec::new();
        for (iv_idx, &(lo, hi, span, path)) in intervals.iter().enumerate() {
            let width = i128::from(hi) - i128::from(lo) + 1;
            if width >= m128 {
                wide.push((lo, hi, span, path));
            } else {
                push_narrow_pieces(iv_idx, lo, hi, m, span, path, &mut narrow);
            }
        }
        if !wide.is_empty() {
            sweep_wide_intervals_vs_residues(&wide, entries, m, collisions);
        }
        if !narrow.is_empty() {
            sweep_narrow_intervals_vs_residues(
                intervals.len(),
                &mut narrow,
                entries,
                m,
                collisions,
            );
        }
    }
}

fn push_narrow_pieces<'a>(
    iv_idx: usize,
    lo: i64,
    hi: i64,
    m: i64,
    span: Span,
    path: &'a [ExclusiveArm],
    out: &mut Vec<NarrowPiece<'a>>,
) {
    let m128 = i128::from(m);
    let lo128 = i128::from(lo);
    let hi128 = i128::from(hi);
    let q_lo = lo128.div_euclid(m128);
    let r_lo = i64::try_from(lo128.rem_euclid(m128)).unwrap_or(0);
    let q_hi = hi128.div_euclid(m128);
    let r_hi = i64::try_from(hi128.rem_euclid(m128)).unwrap_or(0);
    if r_lo <= r_hi {
        out.push(NarrowPiece {
            q: q_lo,
            r_lo,
            r_hi,
            base_lo: lo128,
            span,
            path,
            iv_idx,
        });
    } else {
        out.push(NarrowPiece {
            q: q_lo,
            r_lo,
            r_hi: m - 1,
            base_lo: lo128,
            span,
            path,
            iv_idx,
        });
        out.push(NarrowPiece {
            q: q_hi,
            r_lo: 0,
            r_hi,
            base_lo: hi128 - i128::from(r_hi),
            span,
            path,
            iv_idx,
        });
    }
}

fn sweep_wide_intervals_vs_residues(
    wide: &[IntervalItem<'_>],
    entries: &[ResidueEntry<'_>],
    m: i64,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut res_sorted: Vec<ResidueEntry<'_>> = entries.to_vec();
    res_sorted.sort_unstable_by_key(|e| (e.lo, e.hi));
    let mut hit_re = vec![false; res_sorted.len()];

    let mut horizon = ArmHorizon::default();
    let mut wi = 0usize;
    for (ri, &re) in res_sorted.iter().enumerate() {
        while wi < wide.len() && wide[wi].0 <= re.lo {
            horizon.insert(wide[wi].3, i128::from(wide[wi].1), wi, wide[wi].2);
            wi += 1;
        }
        if let Some((_, ispan)) = horizon.find_conflict(i128::from(re.lo), re.path) {
            hit_re[ri] = true;
            collisions.push(PiecewiseCollision {
                first_span: ispan,
                second_span: re.span,
                witness: Some(re.lo),
            });
        }
    }

    let mut res_horizon = ArmHorizon::default();
    let mut ri = 0usize;
    for &(lo, hi, ispan, ipath) in wide {
        while ri < res_sorted.len() && res_sorted[ri].lo < lo {
            if !hit_re[ri] {
                res_horizon.insert(
                    res_sorted[ri].path,
                    i128::from(res_sorted[ri].hi),
                    ri,
                    res_sorted[ri].span,
                );
            }
            ri += 1;
        }
        if let Some((cand_ri, rspan)) = res_horizon.find_conflict(i128::from(lo), ipath) {
            let re = res_sorted[cand_ri];
            let witness = first_congruent_in_range(lo, hi.min(re.hi), m, re.rem);
            collisions.push(PiecewiseCollision {
                first_span: ispan,
                second_span: rspan,
                witness,
            });
        }
    }
}

fn sweep_narrow_intervals_vs_residues(
    iv_count: usize,
    narrow: &mut [NarrowPiece<'_>],
    entries: &[ResidueEntry<'_>],
    m: i64,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut rems: Vec<i64> = entries.iter().map(|e| e.rem).collect();
    rems.sort_unstable();
    rems.dedup();

    let m128 = i128::from(m);
    let mut res_q: Vec<(i128, i128, usize, ResidueEntry<'_>)> = entries
        .iter()
        .filter_map(|&re| {
            let pos = rems.binary_search(&re.rem).ok()?;
            let q_lo = i128::from(re.lo).div_euclid(m128);
            let q_hi = i128::from(re.hi).div_euclid(m128);
            Some((q_lo, q_hi, pos, re))
        })
        .collect();
    res_q.sort_unstable_by_key(|&(q_lo, q_hi, pos, _)| (q_lo, q_hi, pos));
    narrow.sort_unstable_by_key(|p| (p.q, p.r_lo, p.r_hi, p.iv_idx));

    let seg_n = rems.len().next_power_of_two();
    let mut tree: Vec<ArmHorizon> = (0..seg_n * 2).map(|_| ArmHorizon::default()).collect();
    let mut hit_iv = vec![false; iv_count];
    let mut ri = 0usize;

    for p in narrow.iter() {
        if hit_iv[p.iv_idx] {
            continue;
        }
        while ri < res_q.len() && res_q[ri].0 <= p.q {
            let (_, q_hi, pos, re) = res_q[ri];
            seg_insert(&mut tree, seg_n, pos, re.path, q_hi, ri, re.span);
            ri += 1;
        }
        let l = rems.partition_point(|&r| r < p.r_lo);
        let r = rems.partition_point(|&r| r <= p.r_hi);
        if l < r
            && let Some((cand_ri, rspan)) = seg_query(&tree, seg_n, l, r, p.q, p.path)
        {
            let re = res_q[cand_ri].3;
            let w128 = p.base_lo + i128::from(re.rem - p.r_lo);
            hit_iv[p.iv_idx] = true;
            collisions.push(PiecewiseCollision {
                first_span: p.span,
                second_span: rspan,
                witness: i64::try_from(w128).ok(),
            });
        }
    }
}

fn seg_insert(
    tree: &mut [ArmHorizon],
    seg_n: usize,
    pos: usize,
    path: &[ExclusiveArm],
    val: i128,
    idx: usize,
    span: Span,
) {
    let mut node = seg_n + pos;
    while node >= 1 {
        tree[node].insert(path, val, idx, span);
        node >>= 1;
    }
}

fn merge_best(best: &mut Option<(usize, Span)>, hit: Option<(usize, Span)>) {
    if let Some(cand) = hit
        && best.is_none_or(|(bi, _)| cand.0 < bi)
    {
        *best = Some(cand);
    }
}

fn seg_query(
    tree: &[ArmHorizon],
    seg_n: usize,
    mut l: usize,
    mut r: usize,
    min_val: i128,
    path: &[ExclusiveArm],
) -> Option<(usize, Span)> {
    l += seg_n;
    r += seg_n;
    let mut best: Option<(usize, Span)> = None;
    while l < r {
        if l & 1 == 1 {
            merge_best(&mut best, tree[l].find_conflict(min_val, path));
            l += 1;
        }
        if r & 1 == 1 {
            r -= 1;
            merge_best(&mut best, tree[r].find_conflict(min_val, path));
        }
        l >>= 1;
        r >>= 1;
    }
    best
}
