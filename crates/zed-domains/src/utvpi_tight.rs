//! Multi-hop derived diagonal bound closure (`2x <= d(x-, x+)` and
//! `-2x <= d(x+, x-)`) for [`crate::utvpi`].
//!
//! Contracts zero-reduced-weight SCCs in the Johnson-reweighted doubled graph
//! (collapsing equal-potential chains/rings to single super-nodes in `O(V + E)`),
//! deduplicates `(src_scc, dst_scc)` pairs, and chooses per weakly-connected
//! component between unconditional crossing-portal Dijkstra (`2 * |cross_C|`)
//! and per-pair target Dijkstra (`|pairs_C|`).

use std::collections::BTreeMap;

use zed_ds::{DiGraph, NodeId, UnionFind, tarjan_scc};
use zed_num::{Int, ceil_div, floor_div};

use crate::bound::Bound;
use crate::constraint::UtvpiConstraint;
use crate::diff_graph::{WeightedCsr, build_weighted_csr};
use crate::interval::Interval;
use crate::utvpi_model::update_min;
use crate::utvpi_tight_search::{
    DijkstraScratch, apply_diag_bound, bfs_mark, full_dijkstra_rw, pair_search_cap,
    target_dijkstra_rw,
};

type EdgeTriple = (u32, u32, Int);

struct CondensedCtx {
    var_count: usize,
    comp_count: usize,
    comp_of: Vec<u32>,
    wcc_of: Vec<u32>,
    fwd: WeightedCsr,
    rev: WeightedCsr,
    q: Vec<Int>,
    two: Int,
}

/// Propagates derived multi-hop diagonal bounds `2x <= d(x-, x+)` and
/// `-2x <= d(x+, x-)` from the doubled graph back into `bounds`.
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
    if active_n2p.is_empty() && active_p2n.is_empty() {
        return false;
    }

    let ctx = build_condensed_ctx(var_count, &edges, potentials);
    let cond_n2p = condense_cross_edges(&active_n2p, &ctx.comp_of, potentials);
    let cond_p2n = condense_cross_edges(&active_p2n, &ctx.comp_of, potentials);

    let mut scratch = DijkstraScratch::new(ctx.comp_count);
    let c1 = tighten_dir(&ctx, &cond_n2p, true, &mut scratch, bounds);
    let c2 = tighten_dir(&ctx, &cond_p2n, false, &mut scratch, bounds);
    c1 || c2
}

/// Contracts zero-reduced-weight SCCs (`w + h[u] - h[v] == 0`) in `O(V + E)`
/// so all condensed edges have non-negative reduced weights `rw >= 0`.
fn build_condensed_ctx(var_count: usize, edges: &[EdgeTriple], potentials: &[Int]) -> CondensedCtx {
    let node_count = var_count * 2;
    let mut zero_edges: Vec<(NodeId, NodeId)> = Vec::new();
    let mut rw_edges: Vec<EdgeTriple> = Vec::with_capacity(edges.len());
    for (u, v, w) in edges {
        let rw = w
            .add(&potentials[*u as usize])
            .sub(&potentials[*v as usize]);
        if rw.is_zero() {
            zero_edges.push((NodeId(*u), NodeId(*v)));
        }
        rw_edges.push((*u, *v, rw));
    }

    let zero_graph = DiGraph::from_edges(node_count, &zero_edges);
    let scc = tarjan_scc(&zero_graph);
    let comp_count = scc.components.len();
    let comp_of = scc.component_of;

    let mut cond_raw: Vec<EdgeTriple> = Vec::with_capacity(rw_edges.len());
    for (u, v, rw) in rw_edges {
        let cu = comp_of[u as usize];
        let cv = comp_of[v as usize];
        if cu != cv {
            cond_raw.push((cu, cv, rw));
        }
    }
    cond_raw.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut cond_edges: Vec<EdgeTriple> = Vec::with_capacity(cond_raw.len());
    let mut uf = UnionFind::with_len(comp_count);
    for (cu, cv, rw) in cond_raw {
        if cond_edges
            .last()
            .is_some_and(|&(lu, lv, _)| lu == cu && lv == cv)
        {
            continue;
        }
        let _ = uf.union(cu, cv);
        cond_edges.push((cu, cv, rw));
    }
    let wcc_of: Vec<u32> = (0..comp_count)
        .map(|c| uf.find(u32::try_from(c).unwrap_or(u32::MAX)))
        .collect();
    let fwd = build_weighted_csr(comp_count, &cond_edges);
    let rev_edges: Vec<EdgeTriple> = cond_edges
        .iter()
        .map(|(u, v, w)| (*v, *u, w.clone()))
        .collect();
    let rev = build_weighted_csr(comp_count, &rev_edges);
    let q: Vec<Int> = (0..var_count)
        .map(|i| potentials[2 * i].sub(&potentials[2 * i + 1]))
        .collect();

    CondensedCtx {
        var_count,
        comp_count,
        comp_of,
        wcc_of,
        fwd,
        rev,
        q,
        two: Int::from(2),
    }
}

fn condense_cross_edges(
    cross: &[EdgeTriple],
    comp_of: &[u32],
    potentials: &[Int],
) -> Vec<EdgeTriple> {
    let mut raw: Vec<EdgeTriple> = cross
        .iter()
        .map(|(u, v, w)| {
            let rw = w
                .add(&potentials[*u as usize])
                .sub(&potentials[*v as usize]);
            (comp_of[*u as usize], comp_of[*v as usize], rw)
        })
        .collect();
    raw.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut out: Vec<EdgeTriple> = Vec::with_capacity(raw.len());
    for (cu, cv, rw) in raw {
        if out.last().is_some_and(|&(lu, lv, _)| lu == cu && lv == cv) {
            continue;
        }
        out.push((cu, cv, rw));
    }
    out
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

fn tighten_dir(
    ctx: &CondensedCtx,
    cond_cross: &[EdgeTriple],
    for_upper: bool,
    scratch: &mut DijkstraScratch,
    bounds: &mut [Interval],
) -> bool {
    if cond_cross.is_empty() {
        return false;
    }
    let can_reach = bfs_mark(
        &ctx.rev,
        ctx.comp_count,
        cond_cross.iter().map(|e| e.0 as usize),
    );
    let reached = bfs_mark(
        &ctx.fwd,
        ctx.comp_count,
        cond_cross.iter().map(|e| e.1 as usize),
    );

    let mut changed = false;
    let mut pairs_by_wcc: BTreeMap<u32, BTreeMap<(u32, u32), Vec<usize>>> = BTreeMap::new();
    for i in 0..ctx.var_count {
        if !can_var_tighten(ctx, bounds, i, for_upper) {
            continue;
        }
        let (cu, cv) = if for_upper {
            (ctx.comp_of[2 * i + 1], ctx.comp_of[2 * i])
        } else {
            (ctx.comp_of[2 * i], ctx.comp_of[2 * i + 1])
        };
        if cu == cv {
            let dist = if for_upper {
                ctx.q[i].clone()
            } else {
                ctx.q[i].neg()
            };
            changed |= apply_diag_bound(bounds, i, &dist, &ctx.two, for_upper);
            continue;
        }
        if !can_reach[cu as usize] || !reached[cv as usize] {
            continue;
        }
        let wcc = ctx.wcc_of[cu as usize];
        if wcc != ctx.wcc_of[cv as usize] {
            continue;
        }
        pairs_by_wcc
            .entry(wcc)
            .or_default()
            .entry((cu, cv))
            .or_default()
            .push(i);
    }

    if pairs_by_wcc.is_empty() {
        return changed;
    }

    let mut cross_by_wcc: BTreeMap<u32, Vec<&EdgeTriple>> = BTreeMap::new();
    for edge in cond_cross {
        cross_by_wcc
            .entry(ctx.wcc_of[edge.0 as usize])
            .or_default()
            .push(edge);
    }

    for (wcc, pairs) in pairs_by_wcc {
        let comp_cross = cross_by_wcc.get(&wcc).map_or(&[][..], Vec::as_slice);
        if comp_cross.len() * 2 < pairs.len() {
            changed |= tighten_component_via_portals(ctx, &pairs, comp_cross, for_upper, bounds);
        } else {
            changed |= tighten_component_via_pairs(ctx, &pairs, for_upper, scratch, bounds);
        }
    }
    changed
}

fn can_var_tighten(ctx: &CondensedCtx, bounds: &[Interval], i: usize, for_upper: bool) -> bool {
    if for_upper {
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
    }
}

/// Unconditional crossing-portal tightening on a condensed component: every
/// tightening path `neg(z) ->* pos(z)` MUST traverse an active `n2p` edge
/// (even when `p2n` edges are also present; symmetric for `lo` and `p2n`).
fn tighten_component_via_portals(
    ctx: &CondensedCtx,
    pairs: &BTreeMap<(u32, u32), Vec<usize>>,
    comp_cross: &[&EdgeTriple],
    for_upper: bool,
    bounds: &mut [Interval],
) -> bool {
    let pair_list: Vec<((u32, u32), &[usize])> =
        pairs.iter().map(|(&k, v)| (k, v.as_slice())).collect();
    let mut best: Vec<Option<Int>> = vec![None; pair_list.len()];
    let mut s_rev = DijkstraScratch::new(ctx.comp_count);
    let mut s_fwd = DijkstraScratch::new(ctx.comp_count);

    for &(eu, ev, rw) in comp_cross {
        full_dijkstra_rw(&ctx.rev, *eu as usize, &mut s_rev);
        full_dijkstra_rw(&ctx.fwd, *ev as usize, &mut s_fwd);
        for (slot, &((cu, cv), _)) in pair_list.iter().enumerate() {
            if let (Some(dr), Some(df)) = (&s_rev.dist[cu as usize], &s_fwd.dist[cv as usize]) {
                let total_rw = dr.add(rw).add(df);
                update_min(&mut best[slot], &total_rw);
            }
        }
    }

    let mut changed = false;
    for (slot, &(_, vars)) in pair_list.iter().enumerate() {
        if let Some(d_rw) = &best[slot] {
            for &i in vars {
                let dist = if for_upper {
                    d_rw.add(&ctx.q[i])
                } else {
                    d_rw.sub(&ctx.q[i])
                };
                changed |= apply_diag_bound(bounds, i, &dist, &ctx.two, for_upper);
            }
        }
    }
    changed
}

fn tighten_component_via_pairs(
    ctx: &CondensedCtx,
    pairs: &BTreeMap<(u32, u32), Vec<usize>>,
    for_upper: bool,
    scratch: &mut DijkstraScratch,
    bounds: &mut [Interval],
) -> bool {
    let mut changed = false;
    for (&(cu, cv), vars) in pairs {
        let cap = pair_search_cap(&ctx.q, &ctx.two, vars, for_upper, bounds);
        if let Some(d_rw) =
            target_dijkstra_rw(&ctx.fwd, scratch, cu as usize, cv as usize, cap.as_ref())
        {
            for &i in vars {
                let dist = if for_upper {
                    d_rw.add(&ctx.q[i])
                } else {
                    d_rw.sub(&ctx.q[i])
                };
                changed |= apply_diag_bound(bounds, i, &dist, &ctx.two, for_upper);
            }
        }
    }
    changed
}
