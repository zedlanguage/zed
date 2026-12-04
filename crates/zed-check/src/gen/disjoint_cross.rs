//! Cross-category, cross-modulus, and threshold-free `O(w log w)` symbolic
//! pairwise disjointness helpers backing [`super::disjoint::check_piecewise_disjointness`].

#[path = "disjoint_horizon.rs"]
mod disjoint_horizon;

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::gen_check::disjoint::{ExclusiveArm, PiecewiseCollision, ResidueEntry, SymEntry};

pub(crate) use self::disjoint_horizon::ArmHorizon;
pub use self::disjoint_horizon::branch_paths_exclusive;
use self::disjoint_horizon::{
    ArmCounter, KeyedArmHorizon, crt_witness_in_range, first_congruent_in_range, gcd_i64,
};

#[derive(Clone, Copy)]
struct IndexedSym<'a> {
    e: SymEntry<'a>,
    is_iv: bool,
    idx: usize,
}

pub(crate) fn check_cross_modulus_residues(
    by_mod: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if by_mod.len() < 2 {
        return;
    }
    let mut mods: Vec<i64> = by_mod.keys().copied().collect();
    mods.sort_unstable();
    for (idx, &m1) in mods.iter().enumerate() {
        let Some(e1s) = by_mod.get(&m1) else {
            continue;
        };
        for &m2 in mods.iter().skip(idx + 1) {
            let Some(e2s) = by_mod.get(&m2) else {
                continue;
            };
            check_modulus_pair(m1, e1s, m2, e2s, collisions);
        }
    }
}

fn check_modulus_pair(
    m1: i64,
    e1s: &[ResidueEntry<'_>],
    m2: i64,
    e2s: &[ResidueEntry<'_>],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let g = gcd_i64(m1, m2);
    let mut by_g: FastHashMap<i64, Vec<ResidueEntry<'_>>> = FastHashMap::default();
    for &e1 in e1s {
        by_g.entry(e1.rem.rem_euclid(g)).or_default().push(e1);
    }
    for &e2 in e2s {
        let Some(matches) = by_g.get(&e2.rem.rem_euclid(g)) else {
            continue;
        };
        for &e1 in matches {
            if branch_paths_exclusive(e1.path, e2.path) {
                continue;
            }
            let ilo = e1.lo.max(e2.lo);
            let ihi = e1.hi.min(e2.hi);
            if ilo > ihi {
                continue;
            }
            if let Some(witness) = crt_witness_in_range(m1, e1.rem, m2, e2.rem, ilo, ihi) {
                collisions.push(PiecewiseCollision {
                    first_span: e1.span,
                    second_span: e2.span,
                    witness,
                });
                break;
            }
        }
    }
}

pub(crate) fn check_interval_vs_residue(
    intervals: &[(i64, i64, Span, &[ExclusiveArm])],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if intervals.is_empty() || by_mod.is_empty() {
        return;
    }
    let mut prefix_max_hi = Vec::with_capacity(intervals.len());
    let mut run_max = i64::MIN;
    for &(_, hi, _, _) in intervals {
        run_max = run_max.max(hi);
        prefix_max_hi.push(run_max);
    }
    let mut mods: Vec<i64> = by_mod.keys().copied().collect();
    mods.sort_unstable();
    for m in mods {
        let Some(entries) = by_mod.get(&m) else {
            continue;
        };
        for &re in entries {
            let start = prefix_max_hi.partition_point(|&mhi| mhi < re.lo);
            let end = intervals.partition_point(|&(lo, _, _, _)| lo <= re.hi);
            if start >= end {
                continue;
            }
            for &(lo, hi, ispan, ipath) in &intervals[start..end] {
                if hi < re.lo || branch_paths_exclusive(ipath, re.path) {
                    continue;
                }
                let ilo = lo.max(re.lo);
                let ihi = hi.min(re.hi);
                if let Some(w) = first_congruent_in_range(ilo, ihi, m, re.rem) {
                    collisions.push(PiecewiseCollision {
                        first_span: ispan,
                        second_span: re.span,
                        witness: Some(w),
                    });
                    break;
                }
            }
        }
    }
}

/// Threshold-free `O(w log w)` symbolic split pairwise disjointness check.
///
/// By Fourier–Motzkin elimination over `{None} ∪ Syms`, two non-empty symbolic
/// split intervals `a` and `b` are disjoint iff `(a.hi_sym == b.lo_sym && a.hi_off < b.lo_off)`
/// or `(b.hi_sym == a.lo_sym && b.hi_off < a.lo_off)`. All unordered pairs are
/// partitioned into diagonal (`lo_sym == hi_sym`) and bridge (`lo_sym != hi_sym`)
/// classes and swept in `O(w log w)` with `O(1)` exclusive-arm horizon queries.
pub(crate) fn check_symbolic_splits<'a>(
    symbolics: &[SymEntry<'a>],
    intervals: &[(i64, i64, Span, &'a [ExclusiveArm])],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if symbolics.is_empty() {
        return;
    }
    let mut diags: FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>> = FastHashMap::default();
    let mut bridges: Vec<IndexedSym<'a>> = Vec::new();
    let mut next_idx = 0usize;

    for &s in symbolics {
        if s.lo_sym == s.hi_sym && s.lo_off > s.hi_off {
            continue;
        }
        let item = IndexedSym {
            e: s,
            is_iv: false,
            idx: next_idx,
        };
        next_idx += 1;
        if s.lo_sym == s.hi_sym {
            diags.entry(s.lo_sym).or_default().push(item);
        } else {
            bridges.push(item);
        }
    }
    for &(lo, hi, span, path) in intervals {
        if lo > hi {
            continue;
        }
        diags.entry(None).or_default().push(IndexedSym {
            e: SymEntry {
                lo_sym: None,
                lo_off: lo,
                hi_sym: None,
                hi_off: hi,
                span,
                path,
            },
            is_iv: true,
            idx: next_idx,
        });
        next_idx += 1;
    }

    sweep_diagonal_groups(&mut diags, collisions);
    if !bridges.is_empty() {
        sweep_bridge_vs_diagonal(&bridges, &diags, collisions);
        sweep_bridge_vs_bridge(&bridges, collisions);
    }
}

fn push_ordered_collision(
    a_idx: usize,
    a_span: Span,
    b_idx: usize,
    b_span: Span,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let (first_span, second_span) = if a_idx <= b_idx {
        (a_span, b_span)
    } else {
        (b_span, a_span)
    };
    collisions.push(PiecewiseCollision {
        first_span,
        second_span,
        witness: None,
    });
}

fn sym_opt_key(s: Option<SymId>) -> (u8, u32) {
    match s {
        None => (0, 0),
        Some(id) => (1, id.0),
    }
}

fn sweep_diagonal_groups(
    diags: &mut FastHashMap<Option<SymId>, Vec<IndexedSym<'_>>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut keys: Vec<Option<SymId>> = diags.keys().copied().collect();
    keys.sort_unstable_by_key(|&k| sym_opt_key(k));

    let mut cross_diag = ArmHorizon::default();
    for key in keys {
        let Some(group) = diags.get_mut(&key) else {
            continue;
        };
        group.sort_by_key(|x| (x.e.lo_off, x.e.hi_off, x.idx));

        let mut sym_h = ArmHorizon::default();
        let mut iv_h = ArmHorizon::default();
        for &cur in group.iter() {
            if let Some((pi, ps)) = cross_diag.find_conflict(0, cur.e.path) {
                push_ordered_collision(pi, ps, cur.idx, cur.e.span, collisions);
            }
            let min_hi = i128::from(cur.e.lo_off);
            if let Some((pi, ps)) = sym_h.find_conflict(min_hi, cur.e.path) {
                push_ordered_collision(pi, ps, cur.idx, cur.e.span, collisions);
            } else if !cur.is_iv
                && let Some((pi, ps)) = iv_h.find_conflict(min_hi, cur.e.path)
            {
                push_ordered_collision(pi, ps, cur.idx, cur.e.span, collisions);
            }
            let hi128 = i128::from(cur.e.hi_off);
            if cur.is_iv {
                iv_h.insert(cur.e.path, hi128, cur.idx, cur.e.span);
            } else {
                sym_h.insert(cur.e.path, hi128, cur.idx, cur.e.span);
            }
        }
        for &cur in group.iter() {
            cross_diag.insert(cur.e.path, 1, cur.idx, cur.e.span);
        }
    }
}

fn sweep_bridge_vs_diagonal<'a>(
    bridges: &[IndexedSym<'a>],
    diags: &FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if diags.is_empty() {
        return;
    }
    let mut total_diag = ArmCounter::default();
    let mut diag_by_sym: FastHashMap<Option<SymId>, ArmCounter> = FastHashMap::default();
    let mut all_diags: Vec<IndexedSym<'a>> = Vec::new();
    let mut keys: Vec<Option<SymId>> = diags.keys().copied().collect();
    keys.sort_unstable_by_key(|&k| sym_opt_key(k));
    for k in &keys {
        if let Some(group) = diags.get(k) {
            let cnt = diag_by_sym.entry(*k).or_default();
            for &d in group {
                total_diag.insert(d.e.path);
                cnt.insert(d.e.path);
                all_diags.push(d);
            }
        }
    }
    all_diags.sort_unstable_by_key(|d| d.idx);

    let mut by_hi_sym: FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>> = FastHashMap::default();
    let mut by_lo_sym: FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>> = FastHashMap::default();
    for &b in bridges {
        let tot = total_diag.count_non_exclusive(b.e.path);
        let cu = diag_by_sym
            .get(&b.e.lo_sym)
            .map_or(0, |c| c.count_non_exclusive(b.e.path));
        let cv = diag_by_sym
            .get(&b.e.hi_sym)
            .map_or(0, |c| c.count_non_exclusive(b.e.path));
        if tot > cu + cv
            && let Some(d) = all_diags.iter().find(|d| {
                d.e.lo_sym != b.e.lo_sym
                    && d.e.lo_sym != b.e.hi_sym
                    && !branch_paths_exclusive(d.e.path, b.e.path)
            })
        {
            push_ordered_collision(d.idx, d.e.span, b.idx, b.e.span, collisions);
        }
        by_hi_sym.entry(b.e.hi_sym).or_default().push(b);
        by_lo_sym.entry(b.e.lo_sym).or_default().push(b);
    }
    sweep_bridge_diagonal_cuts(&keys, diags, &mut by_hi_sym, &mut by_lo_sym, collisions);
}

fn sweep_bridge_diagonal_cuts<'a>(
    keys: &[Option<SymId>],
    diags: &FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>>,
    by_hi_sym: &mut FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>>,
    by_lo_sym: &mut FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>>,
    collisions: &mut Vec<PiecewiseCollision>,
) {
    for &k in keys {
        let Some(d_group) = diags.get(&k) else {
            continue;
        };
        if let Some(mut bs) = by_hi_sym.remove(&k) {
            bs.sort_by_key(|b| (b.e.hi_off, b.idx));
            let mut h = ArmHorizon::default();
            let mut di = 0usize;
            for b in bs {
                while di < d_group.len() && d_group[di].e.lo_off <= b.e.hi_off {
                    let d = d_group[di];
                    h.insert(d.e.path, 1, d.idx, d.e.span);
                    di += 1;
                }
                if let Some((pi, ps)) = h.find_conflict(0, b.e.path) {
                    push_ordered_collision(pi, ps, b.idx, b.e.span, collisions);
                }
            }
        }
        if let Some(mut bs) = by_lo_sym.remove(&k) {
            let mut ds: Vec<IndexedSym<'a>> = d_group.to_vec();
            ds.sort_by_key(|d| (std::cmp::Reverse(d.e.hi_off), d.idx));
            bs.sort_by_key(|b| (std::cmp::Reverse(b.e.lo_off), b.idx));
            let mut h = ArmHorizon::default();
            let mut di = 0usize;
            for b in bs {
                while di < ds.len() && ds[di].e.hi_off >= b.e.lo_off {
                    let d = ds[di];
                    h.insert(d.e.path, 1, d.idx, d.e.span);
                    di += 1;
                }
                if let Some((pi, ps)) = h.find_conflict(0, b.e.path) {
                    push_ordered_collision(pi, ps, b.idx, b.e.span, collisions);
                }
            }
        }
    }
}

fn sweep_bridge_vs_bridge(bridges: &[IndexedSym<'_>], collisions: &mut Vec<PiecewiseCollision>) {
    if bridges.len() < 2 {
        return;
    }
    let mut total_br = ArmCounter::default();
    let mut br_by_hi: FastHashMap<Option<SymId>, ArmCounter> = FastHashMap::default();
    let mut br_by_lo: FastHashMap<Option<SymId>, ArmCounter> = FastHashMap::default();
    let mut br_by_pair: FastHashMap<(Option<SymId>, Option<SymId>), ArmCounter> =
        FastHashMap::default();

    for (pos, &b) in bridges.iter().enumerate() {
        let tot = total_br.count_non_exclusive(b.e.path);
        let c_hi = br_by_hi
            .get(&b.e.lo_sym)
            .map_or(0, |c| c.count_non_exclusive(b.e.path));
        let c_lo = br_by_lo
            .get(&b.e.hi_sym)
            .map_or(0, |c| c.count_non_exclusive(b.e.path));
        let c_both = br_by_pair
            .get(&(b.e.hi_sym, b.e.lo_sym))
            .map_or(0, |c| c.count_non_exclusive(b.e.path));
        if tot + c_both > c_hi + c_lo
            && let Some(a) = bridges[..pos].iter().find(|a| {
                a.e.hi_sym != b.e.lo_sym
                    && b.e.hi_sym != a.e.lo_sym
                    && !branch_paths_exclusive(a.e.path, b.e.path)
            })
        {
            push_ordered_collision(a.idx, a.e.span, b.idx, b.e.span, collisions);
        }
        total_br.insert(b.e.path);
        br_by_hi.entry(b.e.hi_sym).or_default().insert(b.e.path);
        br_by_lo.entry(b.e.lo_sym).or_default().insert(b.e.path);
        br_by_pair
            .entry((b.e.lo_sym, b.e.hi_sym))
            .or_default()
            .insert(b.e.path);
    }

    sweep_non_opposing_bridge_cuts(bridges, collisions);
    sweep_opposing_bridge_pairs(bridges, collisions);
}

fn sweep_non_opposing_bridge_cuts<'a>(
    bridges: &[IndexedSym<'a>],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut left_by_s: FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>> = FastHashMap::default();
    let mut right_by_s: FastHashMap<Option<SymId>, Vec<IndexedSym<'a>>> = FastHashMap::default();
    for &b in bridges {
        left_by_s.entry(b.e.hi_sym).or_default().push(b);
        right_by_s.entry(b.e.lo_sym).or_default().push(b);
    }
    let mut cut_syms: Vec<Option<SymId>> = left_by_s
        .keys()
        .copied()
        .filter(|s| right_by_s.contains_key(s))
        .collect();
    cut_syms.sort_unstable_by_key(|&k| sym_opt_key(k));
    for s in cut_syms {
        let (Some(mut ls), Some(mut rs)) = (left_by_s.remove(&s), right_by_s.remove(&s)) else {
            continue;
        };
        ls.sort_by_key(|a| (std::cmp::Reverse(a.e.hi_off), a.idx));
        rs.sort_by_key(|b| (std::cmp::Reverse(b.e.lo_off), b.idx));
        let mut h = KeyedArmHorizon::default();
        let mut li = 0usize;
        for b in rs {
            while li < ls.len() && ls[li].e.hi_off >= b.e.lo_off {
                let a = ls[li];
                h.insert(a.e.lo_sym, a.e.path, 1, a.idx, a.e.span);
                li += 1;
            }
            if let Some((pi, ps)) = h.find_conflict_excluding(b.e.hi_sym, 0, b.e.path) {
                push_ordered_collision(pi, ps, b.idx, b.e.span, collisions);
            }
        }
    }
}

fn sweep_opposing_bridge_pairs<'a>(
    bridges: &[IndexedSym<'a>],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut dir_groups: FastHashMap<(Option<SymId>, Option<SymId>), Vec<IndexedSym<'a>>> =
        FastHashMap::default();
    for &b in bridges {
        dir_groups
            .entry((b.e.lo_sym, b.e.hi_sym))
            .or_default()
            .push(b);
    }
    let mut canon_pairs: Vec<(Option<SymId>, Option<SymId>)> = dir_groups
        .keys()
        .copied()
        .filter(|&(u, v)| sym_opt_key(u) < sym_opt_key(v) && dir_groups.contains_key(&(v, u)))
        .collect();
    canon_pairs.sort_unstable_by_key(|&(u, v)| (sym_opt_key(u), sym_opt_key(v)));
    for (u, v) in canon_pairs {
        let (Some(mut ls), Some(mut rs)) = (dir_groups.remove(&(u, v)), dir_groups.remove(&(v, u)))
        else {
            continue;
        };
        ls.sort_by_key(|a| (std::cmp::Reverse(a.e.hi_off), a.idx));
        rs.sort_by_key(|b| (std::cmp::Reverse(b.e.lo_off), b.idx));
        let mut h = ArmHorizon::default();
        let mut li = 0usize;
        for b in rs {
            while li < ls.len() && ls[li].e.hi_off >= b.e.lo_off {
                let a = ls[li];
                h.insert(a.e.path, -i128::from(a.e.lo_off), a.idx, a.e.span);
                li += 1;
            }
            if let Some((pi, ps)) = h.find_conflict(-i128::from(b.e.hi_off), b.e.path) {
                push_ordered_collision(pi, ps, b.idx, b.e.span, collisions);
            }
        }
    }
}

pub(crate) fn check_symbolic_vs_residue(
    symbolics: &[SymEntry<'_>],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry<'_>>>,
    obligations: &mut Vec<(Span, Span)>,
) {
    if symbolics.is_empty() || by_mod.is_empty() {
        return;
    }
    for &s in symbolics {
        if s.lo_sym == s.hi_sym && s.lo_off > s.hi_off {
            continue;
        }
        for entries in by_mod.values() {
            for &re in entries {
                if !branch_paths_exclusive(s.path, re.path) {
                    obligations.push((s.span, re.span));
                }
            }
        }
    }
}
