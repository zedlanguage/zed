//! Multi-hop derived diagonal bound closure (`2x <= d(x-, x+)` and
//! `-2x <= d(x+, x-)`) for [`crate::utvpi`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::NodeId;
use zed_num::{Int, ceil_div, floor_div};

use crate::bound::Bound;
use crate::constraint::UtvpiConstraint;
use crate::diff_graph::{WeightedCsr, build_weighted_csr};
use crate::interval::Interval;
use crate::utvpi_model::update_min;

type EdgeTriple = (u32, u32, Int);

struct DiagCtx<'a> {
    var_count: usize,
    fwd: WeightedCsr,
    rev: WeightedCsr,
    potentials: &'a [Int],
    q: Vec<Int>,
    two: Int,
}

struct DijkstraScratch {
    dist: Vec<Option<Int>>,
    touched: Vec<usize>,
}

impl DijkstraScratch {
    fn new(node_count: usize) -> Self {
        Self {
            dist: vec![None; node_count],
            touched: Vec::new(),
        }
    }

    fn reset(&mut self) {
        for idx in self.touched.drain(..) {
            self.dist[idx] = None;
        }
    }

    fn set(&mut self, idx: usize, val: Int) {
        if self.dist[idx].is_none() {
            self.touched.push(idx);
        }
        self.dist[idx] = Some(val);
    }
}

/// Propagates derived multi-hop diagonal bounds `2x <= d(x-, x+)` and
/// `-2x <= d(x+, x-)` from the doubled graph back into `bounds`.
///
/// Filters sign-crossing edges by the exact unary-potential tightness theorem
/// (skipping all crossing edges already implied by `bounds`), prunes candidates
/// via certified potentials `p` (`hi <= floor(q_i / 2)` cannot tighten), and
/// runs non-negative Johnson-reweighted Dijkstra only on active candidates.
pub(crate) fn tighten_derived_diagonals(
    var_count: usize,
    constraints: &[UtvpiConstraint],
    potentials: &[Int],
    bounds: &mut [Interval],
) -> bool {
    if !has_active_cross(constraints, bounds) {
        return false;
    }
    let (edges, n2p_edges, p2n_edges) = collect_doubled_binary_edges(constraints);
    let active_n2p = filter_active_cross(&n2p_edges, bounds, true);
    let active_p2n = filter_active_cross(&p2n_edges, bounds, false);
    let node_count = var_count * 2;
    let fwd = build_weighted_csr(node_count, &edges);
    let rev_edges: Vec<EdgeTriple> = edges.iter().map(|(u, v, w)| (*v, *u, w.clone())).collect();
    let rev = build_weighted_csr(node_count, &rev_edges);
    let q: Vec<Int> = (0..var_count)
        .map(|i| potentials[2 * i].sub(&potentials[2 * i + 1]))
        .collect();
    let ctx = DiagCtx {
        var_count,
        fwd,
        rev,
        potentials,
        q,
        two: Int::from(2),
    };

    let hi_cands = collect_cands(&ctx, &active_n2p, true, bounds);
    let lo_cands = collect_cands(&ctx, &active_p2n, false, bounds);
    if hi_cands.is_empty() && lo_cands.is_empty() {
        return false;
    }

    let mut scratch = DijkstraScratch::new(node_count);
    let c1 = tighten_dir(
        &ctx,
        &hi_cands,
        (&active_n2p, p2n_edges.is_empty(), true),
        &mut scratch,
        bounds,
    );
    let c2 = tighten_dir(
        &ctx,
        &lo_cands,
        (&active_p2n, n2p_edges.is_empty(), false),
        &mut scratch,
        bounds,
    );
    c1 || c2
}

/// `O(m)` zero-allocation check for whether any `Sum`/`NegSum` constraint is
/// not already implied by current unary bounds.
fn has_active_cross(constraints: &[UtvpiConstraint], bounds: &[Interval]) -> bool {
    constraints.iter().any(|c| match c {
        UtvpiConstraint::Sum { x, y, bound } if x != y => match (
            bounds[x.0 as usize].hi().and_then(Bound::as_finite),
            bounds[y.0 as usize].hi().and_then(Bound::as_finite),
        ) {
            (Some(ha), Some(hb)) => ha.add(hb) > *bound,
            _ => true,
        },
        UtvpiConstraint::NegSum { x, y, bound } if x != y => match (
            bounds[x.0 as usize].lo().and_then(Bound::as_finite),
            bounds[y.0 as usize].lo().and_then(Bound::as_finite),
        ) {
            (Some(la), Some(lb)) => la.neg().sub(lb) > *bound,
            _ => true,
        },
        _ => false,
    })
}

/// Filters sign-crossing edges to those not already implied by current unary bounds.
///
/// Under potential `π(pos(v)) = hi[v], π(neg(v)) = -hi[v]`, every `Diff` edge,
/// every `NegSum` edge, and every `Sum(a, b, c)` edge with `hi[a] + hi[b] <= c`
/// has non-negative reduced weight; thus any path `neg(z) ->* pos(z)` tightening
/// `hi[z]` must traverse an active `Sum` edge (`hi[a] == +∞ || hi[b] == +∞ ||
/// hi[a] + hi[b] > c`). Symmetric for `lo` and `NegSum`.
fn filter_active_cross(
    cross: &[EdgeTriple],
    bounds: &[Interval],
    for_upper: bool,
) -> Vec<EdgeTriple> {
    cross
        .iter()
        .filter(|(u, v, w)| {
            let a = (*u as usize) / 2;
            let b = (*v as usize) / 2;
            if for_upper {
                match (
                    bounds[a].hi().and_then(Bound::as_finite),
                    bounds[b].hi().and_then(Bound::as_finite),
                ) {
                    (Some(ha), Some(hb)) => ha.add(hb) > *w,
                    _ => true,
                }
            } else {
                match (
                    bounds[a].lo().and_then(Bound::as_finite),
                    bounds[b].lo().and_then(Bound::as_finite),
                ) {
                    (Some(la), Some(lb)) => la.neg().sub(lb) > *w,
                    _ => true,
                }
            }
        })
        .cloned()
        .collect()
}

fn collect_doubled_binary_edges(
    constraints: &[UtvpiConstraint],
) -> (Vec<EdgeTriple>, Vec<EdgeTriple>, Vec<EdgeTriple>) {
    let mut raw: Vec<EdgeTriple> = Vec::with_capacity(constraints.len() * 2);
    for c in constraints {
        match c {
            UtvpiConstraint::Diff { x, y, bound } if x != y => {
                raw.push((y.0 * 2, x.0 * 2, bound.clone()));
                raw.push((x.0 * 2 + 1, y.0 * 2 + 1, bound.clone()));
            }
            UtvpiConstraint::Sum { x, y, bound } if x != y => {
                raw.push((y.0 * 2 + 1, x.0 * 2, bound.clone()));
                raw.push((x.0 * 2 + 1, y.0 * 2, bound.clone()));
            }
            UtvpiConstraint::NegSum { x, y, bound } if x != y => {
                raw.push((y.0 * 2, x.0 * 2 + 1, bound.clone()));
                raw.push((x.0 * 2, y.0 * 2 + 1, bound.clone()));
            }
            _ => {}
        }
    }
    raw.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut edges: Vec<EdgeTriple> = Vec::with_capacity(raw.len());
    let mut n2p = Vec::new();
    let mut p2n = Vec::new();
    for (u, v, w) in raw {
        if edges.last().is_some_and(|&(lu, lv, _)| lu == u && lv == v) {
            continue;
        }
        if (u & 1) == 1 && (v & 1) == 0 {
            n2p.push((u, v, w.clone()));
        } else if (u & 1) == 0 && (v & 1) == 1 {
            p2n.push((u, v, w.clone()));
        }
        edges.push((u, v, w));
    }
    (edges, n2p, p2n)
}

fn collect_cands(
    ctx: &DiagCtx<'_>,
    cross: &[EdgeTriple],
    for_upper: bool,
    bounds: &[Interval],
) -> Vec<usize> {
    if cross.is_empty() {
        return Vec::new();
    }
    let n = ctx.var_count * 2;
    let can_reach = bfs_mark(&ctx.rev, n, cross.iter().map(|e| e.0 as usize));
    let reached = bfs_mark(&ctx.fwd, n, cross.iter().map(|e| e.1 as usize));
    let mut out = Vec::new();
    for i in 0..ctx.var_count {
        let (src, dst) = if for_upper {
            (2 * i + 1, 2 * i)
        } else {
            (2 * i, 2 * i + 1)
        };
        if !can_reach[src] || !reached[dst] {
            continue;
        }
        let can_tighten = if for_upper {
            let min_possible = floor_div(&ctx.q[i], &ctx.two).unwrap_or_default();
            bounds[i]
                .hi()
                .and_then(Bound::as_finite)
                .is_none_or(|hi| *hi > min_possible)
        } else {
            let max_possible = ceil_div(&ctx.q[i], &ctx.two).unwrap_or_default();
            bounds[i]
                .lo()
                .and_then(Bound::as_finite)
                .is_none_or(|lo| *lo < max_possible)
        };
        if can_tighten {
            out.push(i);
        }
    }
    out
}

fn bfs_mark(csr: &WeightedCsr, node_count: usize, seeds: impl Iterator<Item = usize>) -> Vec<bool> {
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

fn tighten_dir(
    ctx: &DiagCtx<'_>,
    cands: &[usize],
    spec: (&[EdgeTriple], bool, bool),
    scratch: &mut DijkstraScratch,
    bounds: &mut [Interval],
) -> bool {
    let (cross, single_crossing_only, for_upper) = spec;
    if cands.is_empty() {
        return false;
    }
    if single_crossing_only && cross.len() * 2 < cands.len() {
        return tighten_via_cross_edges(ctx, cands, cross, for_upper, bounds);
    }
    let mut changed = false;
    for &i in cands {
        let (src, dst, cap) = if for_upper {
            let cap = bounds[i]
                .hi()
                .and_then(Bound::as_finite)
                .map(|hi| hi.mul(&ctx.two).sub(&ctx.q[i]));
            (2 * i + 1, 2 * i, cap)
        } else {
            let cap = bounds[i]
                .lo()
                .and_then(Bound::as_finite)
                .map(|lo| lo.neg().mul(&ctx.two).add(&ctx.q[i]));
            (2 * i, 2 * i + 1, cap)
        };
        if let Some(d_shift) = target_dijkstra(ctx, scratch, src, dst, cap.as_ref()) {
            let dist = if for_upper {
                d_shift.add(&ctx.q[i])
            } else {
                d_shift.sub(&ctx.q[i])
            };
            changed |= apply_diag_bound(bounds, i, &dist, &ctx.two, for_upper);
        }
    }
    changed
}

fn tighten_via_cross_edges(
    ctx: &DiagCtx<'_>,
    cands: &[usize],
    cross: &[EdgeTriple],
    for_upper: bool,
    bounds: &mut [Interval],
) -> bool {
    let mut best: Vec<Option<Int>> = vec![None; cands.len()];
    let mut s_rev = DijkstraScratch::new(ctx.var_count * 2);
    let mut s_fwd = DijkstraScratch::new(ctx.var_count * 2);
    for (u, v, w) in cross {
        full_dijkstra(&ctx.rev, ctx.potentials, true, *u as usize, &mut s_rev);
        full_dijkstra(&ctx.fwd, ctx.potentials, false, *v as usize, &mut s_fwd);
        for (slot, &i) in cands.iter().enumerate() {
            let (src, dst) = if for_upper {
                (2 * i + 1, 2 * i)
            } else {
                (2 * i, 2 * i + 1)
            };
            if let (Some(dr), Some(df)) = (&s_rev.dist[src], &s_fwd.dist[dst]) {
                let d_rev = dr
                    .add(&ctx.potentials[*u as usize])
                    .sub(&ctx.potentials[src]);
                let d_fwd = df
                    .add(&ctx.potentials[dst])
                    .sub(&ctx.potentials[*v as usize]);
                let total = d_rev.add(w).add(&d_fwd);
                update_min(&mut best[slot], &total);
            }
        }
    }
    let mut changed = false;
    for (slot, &i) in cands.iter().enumerate() {
        if let Some(dist) = &best[slot] {
            changed |= apply_diag_bound(bounds, i, dist, &ctx.two, for_upper);
        }
    }
    changed
}

fn apply_diag_bound(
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

fn target_dijkstra(
    ctx: &DiagCtx<'_>,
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
        if cap.is_some_and(|c| d >= *c) {
            break;
        }
        if scratch.dist[u].as_ref().is_some_and(|cur| *cur < d) {
            continue;
        }
        if u == dst {
            return Some(d);
        }
        let pu = &ctx.potentials[u];
        for (vn, w) in ctx
            .fwd
            .outgoing(NodeId(u32::try_from(u).unwrap_or(u32::MAX)))
        {
            let v = vn.index();
            let cand = d.add(w).add(pu).sub(&ctx.potentials[v]);
            if cap.is_some_and(|c| cand >= *c) {
                continue;
            }
            if scratch.dist[v].as_ref().is_none_or(|cur| cand < *cur) {
                scratch.set(v, cand.clone());
                heap.push(Reverse((cand, v)));
            }
        }
    }
    None
}

fn full_dijkstra(
    csr: &WeightedCsr,
    potentials: &[Int],
    is_rev: bool,
    src: usize,
    scratch: &mut DijkstraScratch,
) {
    scratch.reset();
    scratch.set(src, Int::zero());
    let mut heap: BinaryHeap<Reverse<(Int, usize)>> = BinaryHeap::new();
    heap.push(Reverse((Int::zero(), src)));

    while let Some(Reverse((d, u))) = heap.pop() {
        if scratch.dist[u].as_ref().is_some_and(|cur| *cur < d) {
            continue;
        }
        for (vn, w) in csr.outgoing(NodeId(u32::try_from(u).unwrap_or(u32::MAX))) {
            let v = vn.index();
            let w_shift = if is_rev {
                w.add(&potentials[v]).sub(&potentials[u])
            } else {
                w.add(&potentials[u]).sub(&potentials[v])
            };
            let cand = d.add(&w_shift);
            if scratch.dist[v].as_ref().is_none_or(|cur| cand < *cur) {
                scratch.set(v, cand.clone());
                heap.push(Reverse((cand, v)));
            }
        }
    }
}
