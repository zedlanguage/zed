//! Column partitioning and sweep-line helpers for multi-position overload
//! coherence, sub-bucketing records by atom-tag discriminant
//! field and non-NaN floats by monotonic IEEE-754 `totalOrder` key intervals.

use std::collections::BTreeMap;

use zed_domains::Bound;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_types::{Carrier, FloatKind, TypeArena, TypeId, TypeNode};

use crate::ufcs_buckets::{ParamBucket, classify_param_bucket};

use super::multi_bucket::BucketWork;

pub(super) const FLOAT_CARRIERS: [Carrier; 4] =
    [Carrier::F16, Carrier::Bf16, Carrier::F32, Carrier::F64];

pub(super) struct ColPartition {
    pub(super) exact: FastHashMap<ParamBucket, Vec<usize>>,
    pub(super) ints: BTreeMap<(Bound, Bound), Vec<usize>>,
    pub(super) floats: [BTreeMap<(u64, u64), Vec<usize>>; 4],
    /// Keyed by `(is_payload, tag_sym)` so bare `#t` and payload `#t(..)` stay
    /// distinct without unused trait-derive functions.
    pub(super) recs: FastHashMap<(bool, SymId), Vec<usize>>,
    pub(super) rec_wide: Vec<usize>,
    pub(super) wide: Vec<usize>,
}

const fn float_kind_idx(kind: FloatKind) -> usize {
    match kind {
        FloatKind::F16 => 0,
        FloatKind::Bf16 => 1,
        FloatKind::F32 => 2,
        FloatKind::F64 => 3,
    }
}

/// Picks a single canonical atom-discriminant field across one or two groups
/// of record signatures so open records lacking that field fall into
/// `rec_wide` while records carrying distinct atom tags on that field separate
/// cleanly without missing cross-field open-record overlaps.
pub(super) fn pick_record_disc_field(
    arena: &TypeArena,
    groups: &[&[usize]],
    pos: usize,
    get_ty: &dyn Fn(usize, usize) -> TypeId,
) -> Option<SymId> {
    let mut counts: FastHashMap<SymId, usize> = FastHashMap::default();
    for group in groups {
        for &idx in *group {
            let ty = get_ty(idx, pos);
            if let Some(TypeNode::Record(rec)) = arena.get(ty) {
                for field in &rec.fields {
                    if matches!(
                        arena.get(field.ty),
                        Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. })
                    ) {
                        *counts.entry(field.name).or_insert(0) += 1;
                    }
                }
            }
        }
    }
    let mut best_sym: Option<SymId> = None;
    let mut best_cnt: usize = 0;
    for (sym, cnt) in counts {
        let take = match best_sym {
            None => true,
            Some(prev) => cnt > best_cnt || (cnt == best_cnt && sym < prev),
        };
        if take {
            best_sym = Some(sym);
            best_cnt = cnt;
        }
    }
    best_sym
}

pub(super) fn partition_col(
    arena: &TypeArena,
    group: &[usize],
    pos: usize,
    get_ty: &dyn Fn(usize, usize) -> TypeId,
    disc_field: Option<SymId>,
) -> ColPartition {
    let mut exact: FastHashMap<ParamBucket, Vec<usize>> = FastHashMap::default();
    let mut ints: BTreeMap<(Bound, Bound), Vec<usize>> = BTreeMap::new();
    let mut floats: [BTreeMap<(u64, u64), Vec<usize>>; 4] = Default::default();
    let mut recs: FastHashMap<(bool, SymId), Vec<usize>> = FastHashMap::default();
    let mut rec_wide = Vec::new();
    let mut wide = Vec::new();

    for &idx in group {
        let ty = get_ty(idx, pos);
        match classify_param_bucket(arena, ty) {
            ParamBucket::Wide => wide.push(idx),
            ParamBucket::IntLit(_) | ParamBucket::SingleCarrier(Carrier::Int) => {
                ints.entry(int_interval_bounds(arena, ty))
                    .or_default()
                    .push(idx);
            }
            ParamBucket::SingleCarrier(
                carrier @ (Carrier::F16 | Carrier::Bf16 | Carrier::F32 | Carrier::F64),
            ) => {
                if let Some(TypeNode::Float(dom)) = arena.get(ty)
                    && !dom.may_nan()
                    && let Some(range) = dom.key_range()
                {
                    floats[float_kind_idx(dom.kind())]
                        .entry(range)
                        .or_default()
                        .push(idx);
                } else {
                    exact
                        .entry(ParamBucket::SingleCarrier(carrier))
                        .or_default()
                        .push(idx);
                }
            }
            ParamBucket::SingleCarrier(Carrier::Struct) => {
                if let Some(tag) = record_disc_tag(arena, ty, disc_field) {
                    recs.entry(tag).or_default().push(idx);
                } else {
                    rec_wide.push(idx);
                }
            }
            other => exact.entry(other).or_default().push(idx),
        }
    }
    ColPartition {
        exact,
        ints,
        floats,
        recs,
        rec_wide,
        wide,
    }
}

fn record_disc_tag(
    arena: &TypeArena,
    ty: TypeId,
    disc_field: Option<SymId>,
) -> Option<(bool, SymId)> {
    let df = disc_field?;
    let Some(TypeNode::Record(rec)) = arena.get(ty) else {
        return None;
    };
    let fty = rec.field(df)?;
    match arena.get(fty) {
        Some(TypeNode::Atom(tag)) => Some((false, *tag)),
        Some(TypeNode::AtomPayload { tag, .. }) => Some((true, *tag)),
        _ => None,
    }
}

fn int_interval_bounds(arena: &TypeArena, ty: TypeId) -> (Bound, Bound) {
    if let Some(TypeNode::Int(dom)) = arena.get(ty)
        && let zed_domains::Interval::Range { lo, hi } = dom.interval()
    {
        return (lo.clone(), hi.clone());
    }
    (Bound::NegInf, Bound::PosInf)
}

fn prune_active_bounds<'a>(active: &mut Vec<(&'a Bound, &'a [usize])>, lo: &Bound) {
    let mut write = 0;
    for read in 0..active.len() {
        if active[read].0 >= lo {
            active.swap(write, read);
            write += 1;
        }
    }
    active.truncate(write);
}

fn prune_active_u64(active: &mut Vec<(u64, &[usize])>, lo: u64) {
    let mut write = 0;
    for read in 0..active.len() {
        if active[read].0 >= lo {
            active.swap(write, read);
            write += 1;
        }
    }
    active.truncate(write);
}

pub(super) fn sweep_same_ints(
    ints: &BTreeMap<(Bound, Bound), Vec<usize>>,
    wide: &[usize],
    next: usize,
    work: &mut Vec<BucketWork>,
) {
    let mut active: Vec<(&Bound, &[usize])> = Vec::new();
    for ((lo, hi), idxs) in ints {
        if idxs.len() >= 2 {
            work.push(BucketWork::Same(idxs.clone(), next));
        }
        if !wide.is_empty() {
            work.push(BucketWork::Cross(idxs.clone(), wide.to_vec(), next));
        }
        prune_active_bounds(&mut active, lo);
        for &(_, prev_idxs) in &active {
            work.push(BucketWork::Cross(prev_idxs.to_vec(), idxs.clone(), next));
        }
        active.push((hi, idxs.as_slice()));
    }
}

pub(super) fn sweep_cross_ints(
    left: &BTreeMap<(Bound, Bound), Vec<usize>>,
    right: &BTreeMap<(Bound, Bound), Vec<usize>>,
    next: usize,
    work: &mut Vec<BucketWork>,
) {
    let mut l_iter = left.iter().peekable();
    let mut r_iter = right.iter().peekable();
    let mut active_l: Vec<(&Bound, &[usize])> = Vec::new();
    let mut active_r: Vec<(&Bound, &[usize])> = Vec::new();
    while let Some(take_left) = match (l_iter.peek(), r_iter.peek()) {
        (Some(((ll, _), _)), Some(((rl, _), _))) => Some(ll <= rl),
        (Some(_), None) => Some(true),
        (None, Some(_)) => Some(false),
        (None, None) => None,
    } {
        if take_left {
            if let Some(((lo, hi), idxs)) = l_iter.next() {
                prune_active_bounds(&mut active_r, lo);
                for &(_, r_idxs) in &active_r {
                    work.push(BucketWork::Cross(idxs.clone(), r_idxs.to_vec(), next));
                }
                active_l.push((hi, idxs.as_slice()));
            }
        } else if let Some(((lo, hi), idxs)) = r_iter.next() {
            prune_active_bounds(&mut active_l, lo);
            for &(_, l_idxs) in &active_l {
                work.push(BucketWork::Cross(l_idxs.to_vec(), idxs.clone(), next));
            }
            active_r.push((hi, idxs.as_slice()));
        }
    }
}

pub(super) fn sweep_same_floats(
    floats: &BTreeMap<(u64, u64), Vec<usize>>,
    carrier_wide: Option<&Vec<usize>>,
    wide: &[usize],
    next: usize,
    work: &mut Vec<BucketWork>,
) {
    let mut active: Vec<(u64, &[usize])> = Vec::new();
    for (&(lo, hi), idxs) in floats {
        if idxs.len() >= 2 {
            work.push(BucketWork::Same(idxs.clone(), next));
        }
        if let Some(cw) = carrier_wide
            && !cw.is_empty()
        {
            work.push(BucketWork::Cross(idxs.clone(), cw.clone(), next));
        }
        if !wide.is_empty() {
            work.push(BucketWork::Cross(idxs.clone(), wide.to_vec(), next));
        }
        prune_active_u64(&mut active, lo);
        for &(_, prev_idxs) in &active {
            work.push(BucketWork::Cross(prev_idxs.to_vec(), idxs.clone(), next));
        }
        active.push((hi, idxs.as_slice()));
    }
}

pub(super) fn sweep_cross_floats(
    left: &BTreeMap<(u64, u64), Vec<usize>>,
    right: &BTreeMap<(u64, u64), Vec<usize>>,
    next: usize,
    work: &mut Vec<BucketWork>,
) {
    let mut l_iter = left.iter().peekable();
    let mut r_iter = right.iter().peekable();
    let mut active_l: Vec<(u64, &[usize])> = Vec::new();
    let mut active_r: Vec<(u64, &[usize])> = Vec::new();
    while let Some(take_left) = match (l_iter.peek(), r_iter.peek()) {
        (Some(((ll, _), _)), Some(((rl, _), _))) => Some(ll <= rl),
        (Some(_), None) => Some(true),
        (None, Some(_)) => Some(false),
        (None, None) => None,
    } {
        if take_left {
            if let Some((&(lo, hi), idxs)) = l_iter.next() {
                prune_active_u64(&mut active_r, lo);
                for &(_, r_idxs) in &active_r {
                    work.push(BucketWork::Cross(idxs.clone(), r_idxs.to_vec(), next));
                }
                active_l.push((hi, idxs.as_slice()));
            }
        } else if let Some((&(lo, hi), idxs)) = r_iter.next() {
            prune_active_u64(&mut active_l, lo);
            for &(_, l_idxs) in &active_l {
                work.push(BucketWork::Cross(l_idxs.to_vec(), idxs.clone(), next));
            }
            active_r.push((hi, idxs.as_slice()));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::multi_bucket::collect_aligned_candidate_pairs;
    use zed_domains::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16};
    use zed_intern::Interner;
    use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};
    use zed_types::{FloatDomain, TypeArena};

    #[test]
    fn record_discriminant_and_float_interval_buckets_prune_disjoint_and_keep_overlaps() {
        let mut interner = Interner::new();
        let mut arena = TypeArena::new();
        let tag_f = interner.intern("tag");
        let other_f = interner.intern("other");
        let t0 = arena.atom(interner.intern("t0"));
        let t1 = arena.atom(interner.intern("t1"));
        let p0 = arena.atom_payload(interner.intern("p0"), arena.int_ty);
        let p1 = arena.atom_payload(interner.intern("p1"), arena.int_ty);

        let r0 = arena.record([(tag_f, t0)]);
        let r1 = arena.record([(tag_f, t1)]);
        let rp0 = arena.record([(tag_f, p0)]);
        let rp1 = arena.record([(tag_f, p1)]);
        let r_wide = arena.record([(other_f, arena.int_ty)]);
        let any_ty = arena.any;

        // Disjoint bare and payload record tags produce zero pairs among themselves,
        // while `r_wide` (lacking `tag`) and `any_ty` still pair with every record.
        let rec_rows = vec![
            vec![r0, any_ty],     // 0
            vec![r1, any_ty],     // 1
            vec![rp0, any_ty],    // 2
            vec![rp1, any_ty],    // 3
            vec![r_wide, r0],     // 4
            vec![r_wide, r1],     // 5
            vec![any_ty, r_wide], // 6
            vec![r0, r_wide],     // 7
            vec![r1, rp0],        // 8
            vec![r0, r0],         // 9
            vec![r_wide, r_wide], // 10: cross rec_wide x rec_wide
            vec![any_ty, r0],     // 11: cross wide x recs
            vec![r_wide, any_ty], // 12: cross rec_wide x wide
        ];
        let rpairs = collect_aligned_candidate_pairs(&arena, &rec_rows, 2);
        assert!(!rpairs.contains(&(0, 1)));
        assert!(!rpairs.contains(&(0, 2)));
        assert!(!rpairs.contains(&(2, 3)));
        assert!(rpairs.contains(&(0, 4)));
        assert!(rpairs.contains(&(0, 6)));
        assert!(rpairs.contains(&(0, 7)));
        assert!(rpairs.contains(&(0, 9)));
        assert!(rpairs.contains(&(4, 6)));
        assert!(rpairs.contains(&(4, 7)));
        assert!(rpairs.contains(&(4, 10)));
        assert!(rpairs.contains(&(4, 11)));
        assert!(rpairs.contains(&(4, 12)));
        assert!(rpairs.contains(&(5, 6)));
        assert!(!rpairs.contains(&(5, 8)));

        // Disjoint non-NaN floats across all 4 IEEE precisions prune cleanly,
        // while overlapping intervals, `may_nan` (`f64_ty`), and `Any` pair up.
        let f64_a = arena.float(FloatDomain::F64(FloatInterval64::closed(
            CanonF64::new(0.0),
            CanonF64::new(1.0),
            false,
        )));
        let f64_b = arena.float(FloatDomain::F64(FloatInterval64::closed(
            CanonF64::new(0.5),
            CanonF64::new(2.0),
            false,
        )));
        let f64_c = arena.float(FloatDomain::F64(FloatInterval64::closed(
            CanonF64::new(3.0),
            CanonF64::new(4.0),
            false,
        )));
        let f32_a = arena.float(FloatDomain::F32(FloatInterval32::closed(
            CanonF32::new(0.0),
            CanonF32::new(1.0),
            false,
        )));
        let f16_a = arena.float(FloatDomain::F16(FloatInterval16::closed(
            CanonF16::from_f64(0.0),
            CanonF16::from_f64(1.0),
            false,
        )));
        let bf16_a = arena.float(FloatDomain::Bf16(FloatIntervalBf16::closed(
            CanonBf16::from_f64(0.0),
            CanonBf16::from_f64(1.0),
            false,
        )));
        let f64_nan = arena.f64_ty;
        let float_rows = vec![
            vec![f64_a, f64_a],    // 0
            vec![f64_b, f64_c],    // 1: overlaps 0 on col0, disjoint on col1
            vec![f64_c, f64_a],    // 2: disjoint from 0 on col0
            vec![f64_nan, f64_b],  // 3: may_nan crosses col0; overlaps 0,1 on col1
            vec![any_ty, f64_a],   // 4: wide col0
            vec![f64_a, f64_nan],  // 5: col1 may_nan
            vec![f64_a, any_ty],   // 6: col1 wide
            vec![f32_a, f16_a],    // 7: disjoint precision from f64
            vec![bf16_a, f16_a],   // 8: disjoint precision from f32/f64
            vec![f64_b, f64_b],    // 9: overlaps 0 on both cols
            vec![f64_nan, any_ty], // 10: cross carrier_wide x wide
            vec![f64_b, f64_nan],  // 11: cross floats x carrier_wide (left & right)
            vec![any_ty, f64_c],   // 12: right-exhausted float cross sweep
        ];
        let fpairs = collect_aligned_candidate_pairs(&arena, &float_rows, 2);
        assert!(!fpairs.contains(&(0, 1)));
        assert!(!fpairs.contains(&(0, 2)));
        assert!(!fpairs.contains(&(0, 7)));
        assert!(!fpairs.contains(&(7, 8)));
        assert!(fpairs.contains(&(0, 3)));
        assert!(fpairs.contains(&(0, 4)));
        assert!(fpairs.contains(&(0, 5)));
        assert!(fpairs.contains(&(0, 6)));
        assert!(fpairs.contains(&(0, 9)));
        assert!(fpairs.contains(&(0, 10)));
        assert!(fpairs.contains(&(0, 11)));
        assert!(fpairs.contains(&(1, 12)));
        assert!(!fpairs.contains(&(1, 3)));
        assert!(fpairs.contains(&(3, 9)));
        assert!(fpairs.contains(&(3, 4)));
    }
}
