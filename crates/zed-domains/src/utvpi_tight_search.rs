//! Condensed non-negative reduced-weight Dijkstra and bound application helpers
//! for [`crate::utvpi_tight`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::NodeId;
use zed_num::{Int, floor_div};

use crate::bound::Bound;
use crate::diff_graph::WeightedCsr;
use crate::interval::Interval;

pub(crate) struct DijkstraScratch {
    pub(crate) dist: Vec<Option<Int>>,
    touched: Vec<usize>,
}

impl DijkstraScratch {
    pub(crate) fn new(node_count: usize) -> Self {
        Self {
            dist: vec![None; node_count],
            touched: Vec::new(),
        }
    }

    pub(crate) fn reset(&mut self) {
        for idx in self.touched.drain(..) {
            self.dist[idx] = None;
        }
    }

    pub(crate) fn set(&mut self, idx: usize, val: Int) {
        if self.dist[idx].is_none() {
            self.touched.push(idx);
        }
        self.dist[idx] = Some(val);
    }
}

pub(crate) fn pair_search_cap(
    q: &[Int],
    two: &Int,
    vars: &[usize],
    for_upper: bool,
    bounds: &[Interval],
) -> Option<Int> {
    let mut max_cap: Option<Int> = None;
    for &i in vars {
        let var_cap = if for_upper {
            bounds[i]
                .hi()
                .and_then(Bound::as_finite)
                .map(|hi| hi.mul(two).sub(&q[i]))
        } else {
            bounds[i]
                .lo()
                .and_then(Bound::as_finite)
                .map(|lo| lo.neg().mul(two).add(&q[i]))
        };
        let c = var_cap?;
        max_cap = Some(match max_cap {
            Some(cur) if cur >= c => cur,
            _ => c,
        });
    }
    max_cap
}

pub(crate) fn bfs_mark(
    csr: &WeightedCsr,
    node_count: usize,
    seeds: impl Iterator<Item = usize>,
) -> Vec<bool> {
    let mut seen = vec![false; node_count];
    let mut stack = Vec::new();
    for s in seeds {
        if !seen[s] {
            seen[s] = true;
            stack.push(s);
        }
    }
    while let Some(u) = stack.pop() {
        for (v, _) in csr.outgoing(NodeId(u32::try_from(u).unwrap_or(u32::MAX))) {
            let vi = v.index();
            if !seen[vi] {
                seen[vi] = true;
                stack.push(vi);
            }
        }
    }
    seen
}

pub(crate) fn apply_diag_bound(
    bounds: &mut [Interval],
    i: usize,
    dist: &Int,
    two: &Int,
    for_upper: bool,
) -> bool {
    let half = floor_div(dist, two).unwrap_or_default();
    let tightened = if for_upper {
        bounds[i].meet(&Interval::at_most(half))
    } else {
        bounds[i].meet(&Interval::at_least(half.neg()))
    };
    if tightened != bounds[i] {
        bounds[i] = tightened;
        true
    } else {
        false
    }
}

pub(crate) fn target_dijkstra_rw(
    fwd: &WeightedCsr,
    scratch: &mut DijkstraScratch,
    src: usize,
    dst: usize,
    cap: Option<&Int>,
) -> Option<Int> {
    scratch.reset();
    scratch.set(src, Int::zero());
    let mut heap: BinaryHeap<Reverse<(Int, usize)>> = BinaryHeap::new();
    heap.push(Reverse((Int::zero(), src)));

    while let Some(Reverse((d, u))) = heap.pop() {
        if let Some(cur) = &scratch.dist[u]
            && *cur < d
        {
            continue;
        }
        if u == dst {
            return Some(d);
        }
        for (vn, rw) in fwd.outgoing(NodeId(u32::try_from(u).unwrap_or(u32::MAX))) {
            let v = vn.index();
            let cand = d.add(rw);
            if let Some(c) = cap
                && cand >= *c
            {
                continue;
            }
            if !matches!(&scratch.dist[v], Some(cur) if *cur <= cand) {
                scratch.set(v, cand.clone());
                heap.push(Reverse((cand, v)));
            }
        }
    }
    None
}

pub(crate) fn full_dijkstra_rw(csr: &WeightedCsr, src: usize, scratch: &mut DijkstraScratch) {
    scratch.reset();
    scratch.set(src, Int::zero());
    let mut heap: BinaryHeap<Reverse<(Int, usize)>> = BinaryHeap::new();
    heap.push(Reverse((Int::zero(), src)));

    while let Some(Reverse((d, u))) = heap.pop() {
        if let Some(cur) = &scratch.dist[u]
            && *cur < d
        {
            continue;
        }
        for (vn, rw) in csr.outgoing(NodeId(u32::try_from(u).unwrap_or(u32::MAX))) {
            let v = vn.index();
            let cand = d.add(rw);
            if !matches!(&scratch.dist[v], Some(cur) if *cur <= cand) {
                scratch.set(v, cand.clone());
                heap.push(Reverse((cand, v)));
            }
        }
    }
}
