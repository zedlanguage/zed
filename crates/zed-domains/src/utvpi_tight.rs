//! Zero-reduced-weight SCC diagonal bound tightening (`2x <= d(x-, x+)` and
//! `-2x <= d(x+, x-)`) for [`crate::utvpi`].
//!
//! Contracts zero-reduced-weight SCCs in the Johnson-reweighted doubled graph
//! (`w + h[u] - h[v] == 0`) in strictly `O(V + E)` time and derives diagonal
//! bounds from same-SCC pairs (`cu == cv`) and direct condensed cross edges
//! `(cu, cv)` in `O(V + E)` time and `O(V + E)` space. General multi-hop
//! `d(x-, x+)` across distinct positive-weight SCCs is an `n`-pair shortest-path
//! problem and is intentionally not computed; exact integer `Sat`/`Unsat`
//! decidability does not depend on it (see `utvpi_model.rs`).

use zed_ds::{DiGraph, NodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_num::{Int, ceil_div, floor_div};

use crate::bound::Bound;
use crate::constraint::UtvpiConstraint;
use crate::interval::Interval;
use crate::utvpi_tight_search::{apply_diag_bound, build_direct_cross_map};

type EdgeRef<'a> = (u32, u32, &'a Int);

struct CondensedCtx {
    var_count: usize,
    comp_of: Vec<u32>,
    q: Vec<Int>,
    two: Int,
}

/// Propagates derived diagonal bounds `2x <= d(x-, x+)` and `-2x <= d(x+, x-)`
/// from zero-reduced-weight SCCs and direct condensed cross edges into `bounds`
/// in strictly `O(V + E)` time and space.
pub(crate) fn tighten_derived_diagonals(
    var_count: usize,
    constraints: &[UtvpiConstraint],
    potentials: &[Int],
    bounds: &mut [Interval],
) -> bool {
    if !has_active_cross(constraints, bounds) {
        return false;
    }

    let (zero_edges, active_n2p, active_p2n) =
        collect_zero_and_active_cross(constraints, potentials, bounds);
    let zero_graph = DiGraph::from_edges(var_count * 2, &zero_edges);
    let scc = tarjan_scc(&zero_graph);
    let q: Vec<Int> = (0..var_count)
        .map(|i| potentials[2 * i].sub(&potentials[2 * i + 1]))
        .collect();
    let ctx = CondensedCtx {
        var_count,
        comp_of: scc.component_of,
        q,
        two: Int::from(2),
    };

    let cond_n2p = build_direct_cross_map(&active_n2p, &ctx.comp_of, potentials);
    let cond_p2n = build_direct_cross_map(&active_p2n, &ctx.comp_of, potentials);

    let c1 = tighten_dir(&ctx, &cond_n2p, true, bounds);
    let c2 = tighten_dir(&ctx, &cond_p2n, false, bounds);
    c1 || c2
}

/// `O(m)` zero-allocation check for whether any `Sum`/`NegSum` constraint is
/// not already implied by current unary bounds.
fn has_active_cross(constraints: &[UtvpiConstraint], bounds: &[Interval]) -> bool {
    constraints.iter().any(|c| match c {
        UtvpiConstraint::Sum { x, y, bound } if x != y => is_sum_active(bounds, *x, *y, bound),
        UtvpiConstraint::NegSum { x, y, bound } if x != y => {
            is_neg_sum_active(bounds, *x, *y, bound)
        }
        _ => false,
    })
}

fn is_sum_active(
    bounds: &[Interval],
    x: crate::constraint::VarId,
    y: crate::constraint::VarId,
    bound: &Int,
) -> bool {
    match (
        bounds[x.0 as usize].hi().and_then(Bound::as_finite),
        bounds[y.0 as usize].hi().and_then(Bound::as_finite),
    ) {
        (Some(ha), Some(hb)) => ha.add(hb) > *bound,
        _ => true,
    }
}

fn is_neg_sum_active(
    bounds: &[Interval],
    x: crate::constraint::VarId,
    y: crate::constraint::VarId,
    bound: &Int,
) -> bool {
    match (
        bounds[x.0 as usize].lo().and_then(Bound::as_finite),
        bounds[y.0 as usize].lo().and_then(Bound::as_finite),
    ) {
        (Some(la), Some(lb)) => la.neg().sub(lb) > *bound,
        _ => true,
    }
}

fn push_if_zero_rw(
    u: u32,
    v: u32,
    w: &Int,
    potentials: &[Int],
    zero_edges: &mut Vec<(NodeId, NodeId)>,
) {
    if w.add(&potentials[u as usize]) == potentials[v as usize] {
        zero_edges.push((NodeId(u), NodeId(v)));
    }
}

fn collect_zero_and_active_cross<'a>(
    constraints: &'a [UtvpiConstraint],
    potentials: &[Int],
    bounds: &[Interval],
) -> (Vec<(NodeId, NodeId)>, Vec<EdgeRef<'a>>, Vec<EdgeRef<'a>>) {
    let mut zero_edges = Vec::new();
    let mut active_n2p = Vec::new();
    let mut active_p2n = Vec::new();
    for c in constraints {
        match c {
            UtvpiConstraint::Diff { x, y, bound } if x != y => {
                push_if_zero_rw(y.0 * 2, x.0 * 2, bound, potentials, &mut zero_edges);
                push_if_zero_rw(x.0 * 2 + 1, y.0 * 2 + 1, bound, potentials, &mut zero_edges);
            }
            UtvpiConstraint::Sum { x, y, bound } if x != y => {
                let (u1, v1) = (y.0 * 2 + 1, x.0 * 2);
                let (u2, v2) = (x.0 * 2 + 1, y.0 * 2);
                push_if_zero_rw(u1, v1, bound, potentials, &mut zero_edges);
                push_if_zero_rw(u2, v2, bound, potentials, &mut zero_edges);
                if is_sum_active(bounds, *x, *y, bound) {
                    active_n2p.push((u1, v1, bound));
                    active_n2p.push((u2, v2, bound));
                }
            }
            UtvpiConstraint::NegSum { x, y, bound } if x != y => {
                let (u1, v1) = (y.0 * 2, x.0 * 2 + 1);
                let (u2, v2) = (x.0 * 2, y.0 * 2 + 1);
                push_if_zero_rw(u1, v1, bound, potentials, &mut zero_edges);
                push_if_zero_rw(u2, v2, bound, potentials, &mut zero_edges);
                if is_neg_sum_active(bounds, *x, *y, bound) {
                    active_p2n.push((u1, v1, bound));
                    active_p2n.push((u2, v2, bound));
                }
            }
            _ => {}
        }
    }
    (zero_edges, active_n2p, active_p2n)
}

fn tighten_dir(
    ctx: &CondensedCtx,
    cond_cross: &FastHashMap<(u32, u32), Int>,
    for_upper: bool,
    bounds: &mut [Interval],
) -> bool {
    if cond_cross.is_empty() {
        return false;
    }

    let mut changed = false;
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
        } else if let Some(rw) = cond_cross.get(&(cu, cv)) {
            let dist = if for_upper {
                rw.add(&ctx.q[i])
            } else {
                rw.sub(&ctx.q[i])
            };
            changed |= apply_diag_bound(bounds, i, &dist, &ctx.two, for_upper);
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
