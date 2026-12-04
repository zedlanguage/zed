//! Iterative `O(B log^d B + C)` Zomorodian–Edelsbrunner segment-tree + 1D
//! active-heap sweep for multi-dimensional boundary box collision detection.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::radix_sort_by_u64;
use zed_hash::FastHashSet;
use zed_span::Span;

use super::MultiDimBoundary;

/// Collision between two multi-dimensional boundary boxes overlapping at `witness`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiDimBoxCollision {
    /// Span of the earlier boundary box in source order.
    pub first_span: Span,
    /// Span of the later colliding boundary box in source order.
    pub second_span: Span,
    /// Lexicographically smallest coordinate inside the intersection box.
    pub witness: Vec<i64>,
}

enum SweepTask {
    SelfSet {
        ids: Vec<usize>,
        axis: usize,
    },
    Bipartite {
        left: Vec<usize>,
        right: Vec<usize>,
        axis: usize,
    },
}

/// Detects overlapping pairs of equal-dimensional non-empty [`MultiDimBoundary`]
/// boxes in `O(B log^d B + C)` time with zero recursion (handling both shared-axis
/// slices `dp[-1][0..B]` and `sqrt(B) x sqrt(B)` grids linearly up to log factors).
#[must_use]
pub fn check_multi_dim_boundary_collisions(
    boundaries: &[MultiDimBoundary],
) -> Vec<MultiDimBoxCollision> {
    if boundaries.len() < 2 {
        return Vec::new();
    }
    let mut by_dim: Vec<(usize, Vec<usize>)> = Vec::new();
    for (idx, b) in boundaries.iter().enumerate() {
        let dims = b.box_bounds.len();
        if dims == 0 || b.box_bounds.iter().any(|&(lo, hi)| lo > hi) {
            continue;
        }
        if let Some((_, group)) = by_dim.iter_mut().find(|(d, _)| *d == dims) {
            group.push(idx);
        } else {
            by_dim.push((dims, vec![idx]));
        }
    }

    let mut pairs: Vec<(usize, usize)> = Vec::new();
    let mut seen: FastHashSet<(usize, usize)> = FastHashSet::default();
    for (dims, group) in by_dim {
        if group.len() < 2 {
            continue;
        }
        run_dim_sweep(boundaries, dims, group, &mut seen, &mut pairs);
    }

    pairs.sort_unstable_by_key(|&(a, b)| (b, a));
    pairs
        .into_iter()
        .map(|(a, b)| {
            let witness = boundaries[a]
                .box_bounds
                .iter()
                .zip(&boundaries[b].box_bounds)
                .map(|(&(alo, _), &(blo, _))| alo.max(blo))
                .collect();
            MultiDimBoxCollision {
                first_span: boundaries[a].span,
                second_span: boundaries[b].span,
                witness,
            }
        })
        .collect()
}

struct SweepCtx<'a> {
    boxes: &'a [MultiDimBoundary],
    dims: usize,
    seen: &'a mut FastHashSet<(usize, usize)>,
    pairs: &'a mut Vec<(usize, usize)>,
}

impl SweepCtx<'_> {
    fn record_pair(&mut self, a: usize, b: usize) {
        if a != b {
            let ord = if a < b { (a, b) } else { (b, a) };
            if self.seen.insert(ord) {
                self.pairs.push(ord);
            }
        }
    }
}

fn run_dim_sweep(
    boxes: &[MultiDimBoundary],
    dims: usize,
    root_ids: Vec<usize>,
    seen: &mut FastHashSet<(usize, usize)>,
    pairs: &mut Vec<(usize, usize)>,
) {
    let mut ctx = SweepCtx {
        boxes,
        dims,
        seen,
        pairs,
    };
    let mut work = vec![SweepTask::SelfSet {
        ids: root_ids,
        axis: 0,
    }];
    while let Some(task) = work.pop() {
        match task {
            SweepTask::SelfSet { mut ids, axis } => {
                if ids.len() < 2 {
                    continue;
                }
                if ids.len() <= 8 {
                    check_small_self(&mut ctx, &ids, axis);
                } else if axis + 1 >= ctx.dims {
                    sweep_1d_self(&mut ctx, &mut ids, axis);
                } else {
                    partition_self_axis(&mut ctx, &ids, axis, &mut work);
                }
            }
            SweepTask::Bipartite { left, right, axis } => {
                if left.is_empty() || right.is_empty() {
                    continue;
                }
                if left.len() * right.len() <= 16 {
                    check_small_bipartite(&mut ctx, &left, &right, axis);
                } else if axis + 1 >= ctx.dims {
                    sweep_1d_bipartite(&mut ctx, left, right, axis);
                } else {
                    partition_bipartite_axis(ctx.boxes, &left, &right, axis, &mut work);
                }
            }
        }
    }
}

fn overlaps_from(
    a: &MultiDimBoundary,
    b: &MultiDimBoundary,
    start_axis: usize,
    dims: usize,
) -> bool {
    (start_axis..dims).all(|r| {
        let (alo, ahi) = a.box_bounds[r];
        let (blo, bhi) = b.box_bounds[r];
        alo <= bhi && blo <= ahi
    })
}

fn check_small_self(ctx: &mut SweepCtx<'_>, ids: &[usize], axis: usize) {
    for (pos, &i) in ids.iter().enumerate() {
        for &j in &ids[pos + 1..] {
            if overlaps_from(&ctx.boxes[i], &ctx.boxes[j], axis, ctx.dims) {
                ctx.record_pair(i, j);
            }
        }
    }
}

fn check_small_bipartite(ctx: &mut SweepCtx<'_>, left: &[usize], right: &[usize], axis: usize) {
    for &i in left {
        for &j in right {
            if i != j && overlaps_from(&ctx.boxes[i], &ctx.boxes[j], axis, ctx.dims) {
                ctx.record_pair(i, j);
            }
        }
    }
}

#[inline]
const fn bias_i64(v: i64) -> u64 {
    v.cast_unsigned() ^ (1u64 << 63)
}

fn sweep_1d_self(ctx: &mut SweepCtx<'_>, ids: &mut [usize], axis: usize) {
    let boxes = ctx.boxes;
    // Exact tie-breaking equivalence (`A(x) == B(x)`, `RUST_STANDARDS.md` Rule 15):
    // `bias_i64` is a strictly increasing bijection from `i64` onto `u64`, and
    // `zed_ds::radix_sort_by_u64` is a stable LSD sort, so sorting stably by
    // `bias_i64(hi)` then `bias_i64(lo)` yields the exact same order (preserving
    // relative `ids` order on equal `(lo, hi)`) as `ids.sort_by_key(|&i| (lo, hi))`.
    if ids.len() >= 256 {
        radix_sort_by_u64(ids, |&i| bias_i64(boxes[i].box_bounds[axis].1));
        radix_sort_by_u64(ids, |&i| bias_i64(boxes[i].box_bounds[axis].0));
    } else {
        ids.sort_by_key(|&i| boxes[i].box_bounds[axis]);
    }
    let mut head: Option<(i64, usize)> = None;
    let mut active: BinaryHeap<Reverse<(i64, usize)>> = BinaryHeap::new();
    for &idx in ids.iter() {
        let (lo, hi) = ctx.boxes[idx].box_bounds[axis];
        if active.is_empty() {
            if let Some((h, prev)) = head
                && h >= lo
            {
                ctx.record_pair(prev, idx);
                active.push(Reverse((h, prev)));
                active.push(Reverse((hi, idx)));
                head = None;
            } else {
                head = Some((hi, idx));
            }
            continue;
        }
        while active.peek().is_some_and(|&Reverse((h, _))| h < lo) {
            let _ = active.pop();
        }
        for &Reverse((_, prev)) in &active {
            ctx.record_pair(prev, idx);
        }
        active.push(Reverse((hi, idx)));
    }
}

fn sweep_1d_bipartite(ctx: &mut SweepCtx<'_>, left: Vec<usize>, right: Vec<usize>, axis: usize) {
    let mut events: Vec<(i64, u8, i64, usize)> = Vec::with_capacity(left.len() + right.len());
    for i in left {
        let (lo, hi) = ctx.boxes[i].box_bounds[axis];
        events.push((lo, 0, hi, i));
    }
    for j in right {
        let (lo, hi) = ctx.boxes[j].box_bounds[axis];
        events.push((lo, 1, hi, j));
    }
    if events.len() >= 256 {
        radix_sort_by_u64(&mut events, |&(lo, _, _, _)| bias_i64(lo));
    } else {
        events.sort_by_key(|&(lo, side, _, _)| (lo, side));
    }
    let mut active_l: BinaryHeap<Reverse<(i64, usize)>> = BinaryHeap::new();
    let mut active_r: BinaryHeap<Reverse<(i64, usize)>> = BinaryHeap::new();
    for (lo, side, hi, idx) in events {
        while active_l.peek().is_some_and(|&Reverse((h, _))| h < lo) {
            let _ = active_l.pop();
        }
        while active_r.peek().is_some_and(|&Reverse((h, _))| h < lo) {
            let _ = active_r.pop();
        }
        if side == 0 {
            for &Reverse((_, r_id)) in &active_r {
                ctx.record_pair(idx, r_id);
            }
            active_l.push(Reverse((hi, idx)));
        } else {
            for &Reverse((_, l_id)) in &active_l {
                ctx.record_pair(l_id, idx);
            }
            active_r.push(Reverse((hi, idx)));
        }
    }
}

fn build_elem_coords<'a>(
    boxes: &[MultiDimBoundary],
    axis: usize,
    iters: impl IntoIterator<Item = &'a usize>,
) -> Vec<i128> {
    let mut coords = Vec::new();
    for &idx in iters {
        let (lo, hi) = boxes[idx].box_bounds[axis];
        coords.push(i128::from(lo));
        coords.push(i128::from(hi) + 1);
    }
    coords.sort_unstable();
    coords.dedup();
    coords
}

fn all_overlap_on_axis(boxes: &[MultiDimBoundary], ids: &[usize], axis: usize) -> bool {
    let mut max_blo = i64::MIN;
    let mut min_bhi = i64::MAX;
    for &idx in ids {
        let (blo, bhi) = boxes[idx].box_bounds[axis];
        max_blo = max_blo.max(blo);
        min_bhi = min_bhi.min(bhi);
        if max_blo > min_bhi {
            return false;
        }
    }
    max_blo <= min_bhi
}

fn push_bipartite(left: Vec<usize>, right: Vec<usize>, axis: usize, work: &mut Vec<SweepTask>) {
    if !left.is_empty() && !right.is_empty() {
        work.push(SweepTask::Bipartite { left, right, axis });
    }
}

fn partition_self_axis(
    ctx: &mut SweepCtx<'_>,
    ids: &[usize],
    axis: usize,
    work: &mut Vec<SweepTask>,
) {
    let (mut g_lo, mut g_hi) = (i128::MAX, i128::MIN);
    for &idx in ids {
        let (blo, bhi) = ctx.boxes[idx].box_bounds[axis];
        g_lo = g_lo.min(i128::from(blo));
        g_hi = g_hi.max(i128::from(bhi));
    }
    let (root_span, mut root_prop) = split_span_proper(ctx.boxes, ids, axis, g_lo, g_hi);
    if root_span.len() >= 2 {
        work.push(SweepTask::SelfSet {
            ids: root_span.clone(),
            axis: axis + 1,
        });
    }
    push_bipartite(root_span, root_prop.clone(), axis + 1, work);
    if root_prop.len() < 2 {
        return;
    }
    let mut pending_comps = Vec::new();
    push_connected_components(ctx, &mut root_prop, axis, &mut pending_comps, work);
    for comp in pending_comps {
        let coords = build_elem_coords(ctx.boxes, axis, comp.iter());
        if coords.len() >= 2 {
            run_self_seg_tree(ctx, comp, axis, &coords, work);
        }
    }
}

fn run_self_seg_tree(
    ctx: &mut SweepCtx<'_>,
    root_ids: Vec<usize>,
    axis: usize,
    coords: &[i128],
    work: &mut Vec<SweepTask>,
) {
    let mut seg_stack = vec![(0usize, coords.len() - 1, root_ids)];
    while let Some((l, r, cur_ids)) = seg_stack.pop() {
        if cur_ids.len() < 2 || l >= r {
            continue;
        }
        if all_overlap_on_axis(ctx.boxes, &cur_ids, axis) {
            work.push(SweepTask::SelfSet {
                ids: cur_ids,
                axis: axis + 1,
            });
            continue;
        }
        let (span_ids, mut prop) =
            split_span_proper(ctx.boxes, &cur_ids, axis, coords[l], coords[r] - 1);
        let had_span = !span_ids.is_empty();
        if span_ids.len() >= 2 {
            work.push(SweepTask::SelfSet {
                ids: span_ids.clone(),
                axis: axis + 1,
            });
        }
        push_bipartite(span_ids, prop.clone(), axis + 1, work);
        if r - l > 1 && prop.len() >= 2 {
            if had_span {
                let mut sub_comps = Vec::new();
                push_connected_components(ctx, &mut prop, axis, &mut sub_comps, work);
                for sub in sub_comps {
                    let mid = l + (r - l) / 2;
                    let (left_sub, right_sub) = split_mid(ctx.boxes, sub, axis, coords[mid]);
                    seg_stack.push((mid, r, right_sub));
                    seg_stack.push((l, mid, left_sub));
                }
            } else {
                let mid = l + (r - l) / 2;
                let (left_sub, right_sub) = split_mid(ctx.boxes, prop, axis, coords[mid]);
                seg_stack.push((mid, r, right_sub));
                seg_stack.push((l, mid, left_sub));
            }
        }
    }
}

fn push_connected_components(
    ctx: &mut SweepCtx<'_>,
    ids: &mut [usize],
    axis: usize,
    staggered: &mut Vec<Vec<usize>>,
    work: &mut Vec<SweepTask>,
) {
    let boxes = ctx.boxes;
    if ids.len() >= 256 {
        radix_sort_by_u64(ids, |&i| bias_i64(boxes[i].box_bounds[axis].0));
    } else {
        ids.sort_by_key(|&i| boxes[i].box_bounds[axis].0);
    }
    let mut start = 0usize;
    let mut comp_hi = boxes[ids[0]].box_bounds[axis].1;
    for pos in 1..=ids.len() {
        let split = pos == ids.len() || ctx.boxes[ids[pos]].box_bounds[axis].0 > comp_hi;
        if split {
            let slice = &mut ids[start..pos];
            if slice.len() >= 2 {
                if all_overlap_on_axis(ctx.boxes, slice, axis) {
                    if axis + 2 >= ctx.dims {
                        sweep_1d_self(ctx, slice, axis + 1);
                    } else {
                        work.push(SweepTask::SelfSet {
                            ids: slice.to_vec(),
                            axis: axis + 1,
                        });
                    }
                } else {
                    staggered.push(slice.to_vec());
                }
            }
            if pos < ids.len() {
                start = pos;
                comp_hi = ctx.boxes[ids[pos]].box_bounds[axis].1;
            }
        } else {
            comp_hi = comp_hi.max(ctx.boxes[ids[pos]].box_bounds[axis].1);
        }
    }
}

fn split_mid(
    boxes: &[MultiDimBoundary],
    ids: Vec<usize>,
    axis: usize,
    mc: i128,
) -> (Vec<usize>, Vec<usize>) {
    let left: Vec<usize> = ids
        .iter()
        .copied()
        .filter(|&i| i128::from(boxes[i].box_bounds[axis].0) < mc)
        .collect();
    let right: Vec<usize> = ids
        .into_iter()
        .filter(|&i| i128::from(boxes[i].box_bounds[axis].1) >= mc)
        .collect();
    (left, right)
}

fn partition_bipartite_axis(
    boxes: &[MultiDimBoundary],
    left: &[usize],
    right: &[usize],
    axis: usize,
    work: &mut Vec<SweepTask>,
) {
    let coords = build_elem_coords(boxes, axis, left.iter().chain(right.iter()));
    if coords.len() < 2 {
        return;
    }
    let mut seg_stack = vec![(0usize, coords.len() - 1, left.to_vec(), right.to_vec())];
    while let Some((l, r, cur_l, cur_r)) = seg_stack.pop() {
        if cur_l.is_empty() || cur_r.is_empty() || l >= r {
            continue;
        }
        let (span_l, prop_l) = split_span_proper(boxes, &cur_l, axis, coords[l], coords[r] - 1);
        let (span_r, prop_r) = split_span_proper(boxes, &cur_r, axis, coords[l], coords[r] - 1);
        push_bipartite(span_l.clone(), span_r.clone(), axis + 1, work);
        push_bipartite(span_l, prop_r.clone(), axis + 1, work);
        push_bipartite(prop_l.clone(), span_r, axis + 1, work);
        if r - l > 1 && !prop_l.is_empty() && !prop_r.is_empty() {
            let mid = l + (r - l) / 2;
            let (ll, rl) = split_mid(boxes, prop_l, axis, coords[mid]);
            let (lr, rr) = split_mid(boxes, prop_r, axis, coords[mid]);
            seg_stack.push((mid, r, rl, rr));
            seg_stack.push((l, mid, ll, lr));
        }
    }
}

fn split_span_proper(
    boxes: &[MultiDimBoundary],
    ids: &[usize],
    axis: usize,
    seg_lo: i128,
    seg_hi: i128,
) -> (Vec<usize>, Vec<usize>) {
    let mut span = Vec::new();
    let mut prop = Vec::with_capacity(ids.len());
    for &idx in ids {
        let (blo, bhi) = boxes[idx].box_bounds[axis];
        if i128::from(blo) <= seg_lo && seg_hi <= i128::from(bhi) {
            span.push(idx);
        } else if i128::from(blo) <= seg_hi && seg_lo <= i128::from(bhi) {
            prop.push(idx);
        }
    }
    (span, prop)
}
