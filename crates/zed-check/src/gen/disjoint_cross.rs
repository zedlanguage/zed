//! Cross-category, cross-modulus, and symbolic pairwise disjointness helpers
//! backing [`super::disjoint::check_piecewise_disjointness`].

use zed_domains::{UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;

use crate::gen_check::disjoint::{
    ExclusiveArm, PiecewiseCollision, ResidueEntry, SymEntry, arms_exclusive,
};

pub(crate) fn check_cross_modulus_residues(
    by_mod: &FastHashMap<i64, Vec<ResidueEntry>>,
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
    e1s: &[ResidueEntry],
    m2: i64,
    e2s: &[ResidueEntry],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let g = gcd_i64(m1, m2);
    let mut by_g: FastHashMap<i64, Vec<ResidueEntry>> = FastHashMap::default();
    for &e1 in e1s {
        by_g.entry(e1.rem.rem_euclid(g)).or_default().push(e1);
    }
    for &e2 in e2s {
        let Some(matches) = by_g.get(&e2.rem.rem_euclid(g)) else {
            continue;
        };
        for &e1 in matches {
            if arms_exclusive(e1.arm, e2.arm) {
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
    intervals: &[(i64, i64, Span, Option<ExclusiveArm>)],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry>>,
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
            for &(lo, hi, ispan, iarm) in &intervals[start..end] {
                if hi < re.lo || arms_exclusive(iarm, re.arm) {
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

pub(crate) fn check_symbolic_splits(
    symbolics: &[SymEntry],
    intervals: &[(i64, i64, Span, Option<ExclusiveArm>)],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    if symbolics.is_empty() {
        return;
    }
    let mut all: Vec<(SymEntry, bool)> = symbolics.iter().map(|&s| (s, false)).collect();
    for &(lo, hi, span, arm) in intervals {
        all.push((
            SymEntry {
                lo_sym: None,
                lo_off: lo,
                hi_sym: None,
                hi_off: hi,
                span,
                arm,
            },
            true,
        ));
    }
    if all.len() <= 64 {
        for (i, &(a, a_iv)) in all.iter().enumerate() {
            for &(b, b_iv) in all.iter().skip(i + 1) {
                if (a_iv && b_iv) || arms_exclusive(a.arm, b.arm) {
                    continue;
                }
                if symbolic_pair_may_overlap(a, b) {
                    collisions.push(PiecewiseCollision {
                        first_span: a.span,
                        second_span: b.span,
                        witness: None,
                    });
                }
            }
        }
        return;
    }
    check_symbolic_splits_large(&all, collisions);
}

fn check_symbolic_splits_large(all: &[(SymEntry, bool)], collisions: &mut Vec<PiecewiseCollision>) {
    let mut by_lo: FastHashMap<Option<SymId>, Vec<SymEntry>> = FastHashMap::default();
    for &(entry, _) in all {
        by_lo.entry(entry.lo_sym).or_default().push(entry);
    }
    let mut reps: Vec<SymEntry> = Vec::with_capacity(by_lo.len());
    for group in by_lo.values_mut() {
        group.sort_unstable_by_key(|e| (e.lo_off, e.hi_sym, e.hi_off));
        if let Some(&first) = group.first() {
            reps.push(first);
        }
        for pair in group.windows(2) {
            if !arms_exclusive(pair[0].arm, pair[1].arm)
                && symbolic_pair_may_overlap(pair[0], pair[1])
            {
                collisions.push(PiecewiseCollision {
                    first_span: pair[0].span,
                    second_span: pair[1].span,
                    witness: None,
                });
            }
        }
    }
    for (i, &a) in reps.iter().enumerate() {
        for &b in reps.iter().skip(i + 1) {
            if !arms_exclusive(a.arm, b.arm) && symbolic_pair_may_overlap(a, b) {
                collisions.push(PiecewiseCollision {
                    first_span: a.span,
                    second_span: b.span,
                    witness: None,
                });
            }
        }
    }
}

pub(crate) fn check_symbolic_vs_residue(
    symbolics: &[SymEntry],
    by_mod: &FastHashMap<i64, Vec<ResidueEntry>>,
    obligations: &mut Vec<(Span, Span)>,
) {
    if symbolics.is_empty() || by_mod.is_empty() {
        return;
    }
    for &s in symbolics {
        for entries in by_mod.values() {
            for &re in entries {
                if !arms_exclusive(s.arm, re.arm) {
                    obligations.push((s.span, re.span));
                }
            }
        }
    }
}

fn first_congruent_in_range(lo: i64, hi: i64, modulus: i64, rem: i64) -> Option<i64> {
    if lo > hi || modulus <= 0 {
        return None;
    }
    let lo_rem = lo.rem_euclid(modulus);
    let delta = (rem.rem_euclid(modulus) - lo_rem).rem_euclid(modulus);
    let cand = i128::from(lo) + i128::from(delta);
    (cand <= i128::from(hi)).then(|| i64::try_from(cand).unwrap_or(hi))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

fn extended_gcd(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (1i128, 0i128);
    let (mut old_t, mut t) = (0i128, 1i128);
    while r != 0 {
        let q = old_r / r;
        let nr = old_r - q * r;
        old_r = r;
        r = nr;
        let ns = old_s - q * s;
        old_s = s;
        s = ns;
        let nt = old_t - q * t;
        old_t = t;
        t = nt;
    }
    (old_r, old_s, old_t)
}

fn crt_witness_in_range(
    m1: i64,
    r1: i64,
    m2: i64,
    r2: i64,
    lo: i64,
    hi: i64,
) -> Option<Option<i64>> {
    let (m1w, r1w, m2w, r2w) = (
        i128::from(m1),
        i128::from(r1),
        i128::from(m2),
        i128::from(r2),
    );
    let (g, s, _) = extended_gcd(m1w, m2w);
    let diff = r2w - r1w;
    if diff % g != 0 {
        return None;
    }
    let m2_red = m2w / g;
    let lcm = m1w.saturating_mul(m2_red);
    if lcm <= 0 {
        return Some(None);
    }
    let k = ((diff / g) * s).rem_euclid(m2_red);
    let x0 = (r1w + m1w * k).rem_euclid(lcm);
    let lo_w = i128::from(lo);
    let hi_w = i128::from(hi);
    let delta = (x0 - lo_w.rem_euclid(lcm)).rem_euclid(lcm);
    let cand = lo_w + delta;
    if cand <= hi_w {
        Some(i64::try_from(cand).ok())
    } else {
        None
    }
}

fn symbolic_pair_may_overlap(a: SymEntry, b: SymEntry) -> bool {
    if a.hi_sym == b.lo_sym && a.hi_off < b.lo_off {
        return false;
    }
    if b.hi_sym == a.lo_sym && b.hi_off < a.lo_off {
        return false;
    }
    let mut vars: FastHashMap<SymId, VarId> = FastHashMap::default();
    let mut next_id = 1u32;
    let mut get_var = |s: SymId| -> VarId {
        *vars.entry(s).or_insert_with(|| {
            let id = VarId(next_id);
            next_id = next_id.saturating_add(1);
            id
        })
    };
    let a_lo = a.lo_sym.map(&mut get_var);
    let a_hi = a.hi_sym.map(&mut get_var);
    let b_lo = b.lo_sym.map(&mut get_var);
    let b_hi = b.hi_sym.map(&mut get_var);
    let mut solver = UtvpiSolver::new(next_id as usize);
    let k = VarId(0);
    let ok = add_sym_bound(&mut solver, k, a_lo, a.lo_off, true)
        && add_sym_bound(&mut solver, k, a_hi, a.hi_off, false)
        && add_sym_bound(&mut solver, k, b_lo, b.lo_off, true)
        && add_sym_bound(&mut solver, k, b_hi, b.hi_off, false);
    if !ok {
        return true;
    }
    !matches!(solver.solve(), Ok(UtvpiSolution::Unsat))
}

fn add_sym_bound(
    solver: &mut UtvpiSolver,
    k: VarId,
    sym: Option<VarId>,
    off: i64,
    is_lower: bool,
) -> bool {
    let c = match (sym, is_lower) {
        (Some(s), true) => UtvpiConstraint::Diff {
            x: s,
            y: k,
            bound: Int::from(off.saturating_neg()),
        },
        (Some(s), false) => UtvpiConstraint::Diff {
            x: k,
            y: s,
            bound: Int::from(off),
        },
        (None, true) => UtvpiConstraint::Lower {
            var: k,
            bound: Int::from(off),
        },
        (None, false) => UtvpiConstraint::Upper {
            var: k,
            bound: Int::from(off),
        },
    };
    solver.add(c).is_ok()
}
