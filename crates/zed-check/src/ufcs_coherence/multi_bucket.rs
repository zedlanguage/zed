//! Iterative `O(N log N)` multi-position arity & parameter sub-bucketing for
//! declaration-site overload coherence (`S4-20`).
//!
//! Partitions candidate overloads by compatible call arity first and then
//! iteratively refines colliding buckets across parameter positions `0..arity`
//! (grouping identical `Int` intervals and running two-pointer interval sweeps
//! across distinct overlapping intervals), eliminating `O(N^2)` sweeps whenever
//! `N` overloads share parameter 0 (or any prefix) and diverge later.

use std::collections::BTreeMap;

use zed_types::{TypeArena, TypeId};

use crate::env::FnSig;
use crate::ufcs_buckets::ParamBucket;

use super::partition::{
    ColPartition, FLOAT_CARRIERS, partition_col, pick_record_disc_field, sweep_cross_floats,
    sweep_cross_ints, sweep_same_floats, sweep_same_ints,
};

pub(super) enum BucketWork {
    Same(Vec<usize>, usize),
    Cross(Vec<usize>, Vec<usize>, usize),
}

#[inline]
pub(super) const fn ordered_pair(a: usize, b: usize) -> (usize, usize) {
    if a < b { (a, b) } else { (b, a) }
}

/// Collects all candidate positional-overlap signature pairs across compatible
/// call arities `k`, sub-bucketing across every parameter position `0..k`.
pub(super) fn collect_positional_candidate_pairs(
    arena: &TypeArena,
    sigs: &[FnSig],
) -> Vec<(usize, usize)> {
    let mut by_arity: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (idx, sig) in sigs.iter().enumerate() {
        let min_k = sig.params.iter().filter(|p| !p.has_default).count();
        let max_k = sig.params.len();
        for k in min_k..=max_k {
            by_arity.entry(k).or_default().push(idx);
        }
    }
    let mut pairs = Vec::new();
    for (arity, group) in by_arity {
        if group.len() < 2 {
            continue;
        }
        collect_matrix_pairs_into(
            arena,
            group,
            arity,
            &|idx, pos| sigs[idx].params[pos].ty,
            &mut pairs,
        );
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

/// Collects candidate pairs sharing exact parameter count `sig.params.len()`,
/// sub-bucketing across all parameter positions `0..len`.
pub(super) fn collect_same_arity_candidate_pairs(
    arena: &TypeArena,
    sigs: &[FnSig],
) -> Vec<(usize, usize)> {
    let mut by_arity: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (idx, sig) in sigs.iter().enumerate() {
        by_arity.entry(sig.params.len()).or_default().push(idx);
    }
    let mut pairs = Vec::new();
    for (arity, group) in by_arity {
        if group.len() < 2 {
            continue;
        }
        collect_matrix_pairs_into(
            arena,
            group,
            arity,
            &|idx, pos| sigs[idx].params[pos].ty,
            &mut pairs,
        );
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

/// Collects candidate pairs over a uniform-width aligned type matrix
/// (`rows.len()` entries, each of length `arity`).
pub(super) fn collect_aligned_candidate_pairs(
    arena: &TypeArena,
    rows: &[Vec<TypeId>],
    arity: usize,
) -> Vec<(usize, usize)> {
    if rows.len() < 2 {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    collect_matrix_pairs_into(
        arena,
        (0..rows.len()).collect(),
        arity,
        &|idx, pos| rows[idx][pos],
        &mut pairs,
    );
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

fn collect_matrix_pairs_into(
    arena: &TypeArena,
    initial: Vec<usize>,
    arity: usize,
    get_ty: &dyn Fn(usize, usize) -> TypeId,
    pairs: &mut Vec<(usize, usize)>,
) {
    let mut work = vec![BucketWork::Same(initial, 0)];
    while let Some(task) = work.pop() {
        match task {
            BucketWork::Same(group, pos) => {
                step_same_bucket(arena, group, pos, arity, get_ty, &mut work, pairs);
            }
            BucketWork::Cross(left, right, pos) => {
                step_cross_buckets(arena, left, right, pos, arity, get_ty, &mut work, pairs);
            }
        }
    }
}

fn step_same_bucket(
    arena: &TypeArena,
    group: Vec<usize>,
    pos: usize,
    arity: usize,
    get_ty: &dyn Fn(usize, usize) -> TypeId,
    work: &mut Vec<BucketWork>,
    pairs: &mut Vec<(usize, usize)>,
) {
    if group.len() < 2 {
        return;
    }
    if pos >= arity || group.len() == 2 {
        for a in 0..group.len() {
            for b in (a + 1)..group.len() {
                pairs.push(ordered_pair(group[a], group[b]));
            }
        }
        return;
    }
    let disc = pick_record_disc_field(arena, &[&group], pos, get_ty);
    let part = partition_col(arena, &group, pos, get_ty, disc);
    let next = pos + 1;
    for (key, idxs) in &part.exact {
        if idxs.len() >= 2 {
            work.push(BucketWork::Same(idxs.clone(), next));
        }
        if let Some(carrier) = key.parent_carrier()
            && let Some(c_idxs) = part.exact.get(&ParamBucket::SingleCarrier(carrier))
        {
            work.push(BucketWork::Cross(idxs.clone(), c_idxs.clone(), next));
        }
        if !part.wide.is_empty() {
            work.push(BucketWork::Cross(idxs.clone(), part.wide.clone(), next));
        }
    }
    sweep_same_ints(&part.ints, &part.wide, next, work);
    for (k_idx, carrier) in FLOAT_CARRIERS.iter().enumerate() {
        let c_wide = part.exact.get(&ParamBucket::SingleCarrier(*carrier));
        sweep_same_floats(&part.floats[k_idx], c_wide, &part.wide, next, work);
    }
    push_same_records(&part, next, work);
    if part.wide.len() >= 2 {
        work.push(BucketWork::Same(part.wide, next));
    }
}

fn push_same_records(part: &ColPartition, next: usize, work: &mut Vec<BucketWork>) {
    for idxs in part.recs.values() {
        if idxs.len() >= 2 {
            work.push(BucketWork::Same(idxs.clone(), next));
        }
        if !part.rec_wide.is_empty() {
            work.push(BucketWork::Cross(idxs.clone(), part.rec_wide.clone(), next));
        }
        if !part.wide.is_empty() {
            work.push(BucketWork::Cross(idxs.clone(), part.wide.clone(), next));
        }
    }
    if part.rec_wide.len() >= 2 {
        work.push(BucketWork::Same(part.rec_wide.clone(), next));
    }
    if !part.rec_wide.is_empty() && !part.wide.is_empty() {
        work.push(BucketWork::Cross(
            part.rec_wide.clone(),
            part.wide.clone(),
            next,
        ));
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative cross-bucket refinement needs arena, left/right slices, position, arity, accessor, work stack, and output"
)]
fn step_cross_buckets(
    arena: &TypeArena,
    left: Vec<usize>,
    right: Vec<usize>,
    pos: usize,
    arity: usize,
    get_ty: &dyn Fn(usize, usize) -> TypeId,
    work: &mut Vec<BucketWork>,
    pairs: &mut Vec<(usize, usize)>,
) {
    if left.is_empty() || right.is_empty() {
        return;
    }
    if pos >= arity || (left.len() == 1 && right.len() == 1) {
        for &l in &left {
            for &r in &right {
                if l != r {
                    pairs.push(ordered_pair(l, r));
                }
            }
        }
        return;
    }
    let disc = pick_record_disc_field(arena, &[&left, &right], pos, get_ty);
    let pl = partition_col(arena, &left, pos, get_ty, disc);
    let pr = partition_col(arena, &right, pos, get_ty, disc);
    let next = pos + 1;
    push_cross_exact(&pl, &pr, next, work);
    sweep_cross_ints(&pl.ints, &pr.ints, next, work);
    push_cross_floats(&pl, &pr, next, work);
    push_cross_records(&pl, &pr, next, work);
    if !pr.wide.is_empty() {
        for idxs in pl.ints.values() {
            work.push(BucketWork::Cross(idxs.clone(), pr.wide.clone(), next));
        }
    }
    if !pl.wide.is_empty() {
        for idxs in pr.ints.values() {
            work.push(BucketWork::Cross(pl.wide.clone(), idxs.clone(), next));
        }
    }
    if !pl.wide.is_empty() && !pr.wide.is_empty() {
        work.push(BucketWork::Cross(pl.wide, pr.wide, next));
    }
}

fn push_cross_floats(
    pl: &ColPartition,
    pr: &ColPartition,
    next: usize,
    work: &mut Vec<BucketWork>,
) {
    for (k_idx, carrier) in FLOAT_CARRIERS.iter().enumerate() {
        sweep_cross_floats(&pl.floats[k_idx], &pr.floats[k_idx], next, work);
        let r_cw = pr.exact.get(&ParamBucket::SingleCarrier(*carrier));
        for idxs in pl.floats[k_idx].values() {
            if let Some(cw) = r_cw {
                work.push(BucketWork::Cross(idxs.clone(), cw.clone(), next));
            }
            if !pr.wide.is_empty() {
                work.push(BucketWork::Cross(idxs.clone(), pr.wide.clone(), next));
            }
        }
        let l_cw = pl.exact.get(&ParamBucket::SingleCarrier(*carrier));
        for idxs in pr.floats[k_idx].values() {
            if let Some(cw) = l_cw {
                work.push(BucketWork::Cross(cw.clone(), idxs.clone(), next));
            }
            if !pl.wide.is_empty() {
                work.push(BucketWork::Cross(pl.wide.clone(), idxs.clone(), next));
            }
        }
    }
}

fn push_cross_records(
    pl: &ColPartition,
    pr: &ColPartition,
    next: usize,
    work: &mut Vec<BucketWork>,
) {
    for (tag, l_idxs) in &pl.recs {
        if let Some(r_idxs) = pr.recs.get(tag) {
            work.push(BucketWork::Cross(l_idxs.clone(), r_idxs.clone(), next));
        }
        if !pr.rec_wide.is_empty() {
            work.push(BucketWork::Cross(l_idxs.clone(), pr.rec_wide.clone(), next));
        }
        if !pr.wide.is_empty() {
            work.push(BucketWork::Cross(l_idxs.clone(), pr.wide.clone(), next));
        }
    }
    for r_idxs in pr.recs.values() {
        if !pl.rec_wide.is_empty() {
            work.push(BucketWork::Cross(pl.rec_wide.clone(), r_idxs.clone(), next));
        }
        if !pl.wide.is_empty() {
            work.push(BucketWork::Cross(pl.wide.clone(), r_idxs.clone(), next));
        }
    }
    if !pl.rec_wide.is_empty() && !pr.rec_wide.is_empty() {
        work.push(BucketWork::Cross(
            pl.rec_wide.clone(),
            pr.rec_wide.clone(),
            next,
        ));
    }
    if !pl.rec_wide.is_empty() && !pr.wide.is_empty() {
        work.push(BucketWork::Cross(
            pl.rec_wide.clone(),
            pr.wide.clone(),
            next,
        ));
    }
    if !pl.wide.is_empty() && !pr.rec_wide.is_empty() {
        work.push(BucketWork::Cross(
            pl.wide.clone(),
            pr.rec_wide.clone(),
            next,
        ));
    }
}

fn push_cross_exact(pl: &ColPartition, pr: &ColPartition, next: usize, work: &mut Vec<BucketWork>) {
    for (key, l_idxs) in &pl.exact {
        if let Some(r_idxs) = pr.exact.get(key) {
            work.push(BucketWork::Cross(l_idxs.clone(), r_idxs.clone(), next));
        }
        if let Some(carrier) = key.parent_carrier()
            && let Some(r_carrier) = pr.exact.get(&ParamBucket::SingleCarrier(carrier))
        {
            work.push(BucketWork::Cross(l_idxs.clone(), r_carrier.clone(), next));
        }
        if !pr.wide.is_empty() {
            work.push(BucketWork::Cross(l_idxs.clone(), pr.wide.clone(), next));
        }
    }
    for (key, r_idxs) in &pr.exact {
        if let Some(carrier) = key.parent_carrier()
            && let Some(l_carrier) = pl.exact.get(&ParamBucket::SingleCarrier(carrier))
        {
            work.push(BucketWork::Cross(l_carrier.clone(), r_idxs.clone(), next));
        }
        if !pl.wide.is_empty() {
            work.push(BucketWork::Cross(pl.wide.clone(), r_idxs.clone(), next));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_domains::{Bound, Interval};
    use zed_intern::Interner;
    use zed_num::Int;

    #[test]
    fn aligned_multi_bucket_covers_wide_carrier_sub_and_interval_cross_sweeps() {
        let mut interner = Interner::new();
        let mut arena = TypeArena::new();
        let a_sym = interner.intern("a");
        let b_sym = interner.intern("b");
        let atom_a = arena.atom(a_sym);
        let atom_b = arena.atom(b_sym);
        let any_atom = arena.any_atom;
        let any_ty = arena.any;
        let int_0_10 = arena.int_interval(Interval::closed(
            Bound::Finite(Int::from(0)),
            Bound::Finite(Int::from(10)),
        ));
        let int_5_15 = arena.int_interval(Interval::closed(
            Bound::Finite(Int::from(5)),
            Bound::Finite(Int::from(15)),
        ));
        let int_20_30 = arena.int_interval(Interval::closed(
            Bound::Finite(Int::from(20)),
            Bound::Finite(Int::from(30)),
        ));

        // Trivial < 2 rows returns empty.
        assert!(collect_aligned_candidate_pairs(&arena, &[], 2).is_empty());
        assert!(collect_aligned_candidate_pairs(&arena, &[vec![any_ty, any_ty]], 2).is_empty());

        // Exercise Same + Cross with Wide (`Any`), Carrier (`Atom`) vs Sub (`#a`/`#b`),
        // and overlapping + disjoint Int intervals across 2 columns.
        let rows = vec![
            vec![int_0_10, atom_a],    // 0
            vec![int_5_15, any_atom],  // 1: overlaps 0 on col0 & carrier on col1
            vec![int_0_10, any_ty],    // 2: overlaps 0,1 on col0 & wide on col1
            vec![int_5_15, any_ty],    // 3: overlaps 0,1,2 on col0 & wide on col1
            vec![int_20_30, atom_b],   // 4: disjoint from 0..3 on col0
            vec![any_ty, int_0_10],    // 5: wide col0, int col1
            vec![any_ty, int_5_15],    // 6: wide col0, overlapping int col1
            vec![atom_a, int_0_10],    // 7: exact atom_a col0
            vec![any_atom, int_5_15],  // 8: carrier col0 vs atom_a + overlapping int col1
            vec![any_atom, any_ty],    // 9: carrier col0 + wide col1
            vec![atom_b, any_ty],      // 10: exact atom_b col0 + wide col1
            vec![int_0_10, int_20_30], // 11: exercises right-exhausted & left-exhausted sweeps
        ];
        let pairs = collect_aligned_candidate_pairs(&arena, &rows, 2);
        // Must detect genuine cross-column overlaps:
        assert!(pairs.contains(&(0, 1)));
        assert!(pairs.contains(&(0, 2)));
        assert!(pairs.contains(&(1, 2)));
        assert!(pairs.contains(&(2, 3)));
        assert!(pairs.contains(&(5, 6)));
        assert!(pairs.contains(&(7, 8)));
        assert!(pairs.contains(&(7, 9)));
        assert!(pairs.contains(&(8, 10)));
        assert!(pairs.contains(&(2, 5)));
        assert!(pairs.contains(&(3, 6)));
        // Must prune disjoint rows:
        // - row 4 (`[20..=30]`) is disjoint from rows 0..3 on col 0,
        // - rows 0 & 4 (`atom_a`/`atom_b`) are disjoint from row 5 (`[0..=10]`) on col 1.
        assert!(!pairs.contains(&(0, 4)));
        assert!(!pairs.contains(&(1, 4)));
        assert!(!pairs.contains(&(0, 5)));
        assert!(!pairs.contains(&(4, 5)));
        assert!(!pairs.contains(&(7, 10)));
    }
}
