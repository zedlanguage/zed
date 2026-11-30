//! Per-SCC classification, Bellman–Ford negative-cycle detection and Johnson
//! potential computation, and Johnson-reweighted Dijkstra propagation for
//! [`crate::diff_graph`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::{NodeId, SccResult};
use zed_num::Int;

use crate::constraint::VarId;
use crate::diff_graph::{DiffUnsatWitness, WeightedCsr, relax_edge};

/// Structural solver dispatch class for a single Tarjan SCC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SccKind {
    Singleton,
    SimpleCycle,
    NonNegative,
    Reweighted,
}

/// Prepared SCC schedule and optional Johnson potentials for negative-edge SCCs.
pub(crate) struct SccSchedule {
    pub(crate) kinds: Vec<SccKind>,
    pub(crate) potentials: Option<Vec<Int>>,
}

/// Classifies every SCC in `fwd` and certifies negative-cycle freedom.
///
/// - Singleton SCCs: `O(1)`.
/// - Simple cycles (`|E_C| == |C|`): `O(|C|)` exact cycle sum check + exact witness.
/// - Non-negative multi-cycle SCCs: `O((|C| + |E_C|) log |C|)` Dijkstra.
/// - Negative-edge multi-cycle SCCs: exact per-SCC Bellman–Ford (`O(|C| * |E_C|)`)
///   producing either a verified [`DiffUnsatWitness::NegativeCycle`] or valid
///   Johnson reweighting potentials `h` so all four bound/model passes run in
///   `O((|C| + |E_C|) log |C|)` Dijkstra.
pub(crate) fn prepare_sccs(
    csr: &WeightedCsr,
    scc: &SccResult,
    var_count: usize,
) -> Result<SccSchedule, DiffUnsatWitness> {
    let mut kinds = Vec::with_capacity(scc.components.len());
    let mut local_idx: Option<Vec<usize>> = None;
    let mut potentials: Option<Vec<Int>> = None;

    for (comp_id, comp) in scc.components.iter().enumerate() {
        if comp.len() <= 1 {
            kinds.push(SccKind::Singleton);
            continue;
        }
        let cid = u32::try_from(comp_id).unwrap_or(u32::MAX);
        let (all_non_neg, is_simple_cycle, cycle_sum) = scan_scc_shape(csr, scc, cid, comp);
        if is_simple_cycle {
            if cycle_sum.is_negative() {
                let cycle = trace_simple_cycle_vars(csr, scc, cid, comp);
                return Err(DiffUnsatWitness::NegativeCycle {
                    cycle,
                    total_weight: cycle_sum,
                });
            }
            kinds.push(SccKind::SimpleCycle);
        } else if all_non_neg {
            kinds.push(SccKind::NonNegative);
        } else {
            let slot_map = local_idx.get_or_insert_with(|| build_local_indices(scc, var_count));
            let pot_buf = potentials.get_or_insert_with(|| vec![Int::zero(); var_count]);
            bellman_ford_scc(csr, scc, cid, comp, slot_map, pot_buf)?;
            kinds.push(SccKind::Reweighted);
        }
    }
    Ok(SccSchedule { kinds, potentials })
}

fn scan_scc_shape(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
) -> (bool, bool, Int) {
    let mut all_non_neg = true;
    let mut is_simple_cycle = true;
    let mut cycle_sum = Int::zero();
    for &u in comp {
        let mut internal_deg = 0usize;
        for (v, w) in csr.outgoing(u) {
            if scc.component_of[v.index()] == cid {
                internal_deg += 1;
                if w.is_negative() {
                    all_non_neg = false;
                }
                cycle_sum = cycle_sum.add(w);
            }
        }
        if internal_deg != 1 {
            is_simple_cycle = false;
        }
    }
    (all_non_neg, is_simple_cycle, cycle_sum)
}

fn build_local_indices(scc: &SccResult, var_count: usize) -> Vec<usize> {
    let mut map = vec![0usize; var_count];
    for comp in &scc.components {
        for (li, &u) in comp.iter().enumerate() {
            map[u.index()] = li;
        }
    }
    map
}

fn trace_simple_cycle_vars(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
) -> Vec<VarId> {
    let mut cycle = Vec::with_capacity(comp.len());
    let mut cur = comp[0];
    for _ in 0..comp.len() {
        cycle.push(VarId(cur.0));
        let mut next_v = None;
        for (v, _) in csr.outgoing(cur) {
            if scc.component_of[v.index()] == cid {
                next_v = Some(v);
                break;
            }
        }
        let Some(nv) = next_v else {
            break;
        };
        cur = nv;
    }
    cycle
}

/// Exact per-SCC Bellman–Ford negative-cycle detector and Johnson potential solver.
///
/// Rule 4 complexity bound: runs at most `|C|` edge-relaxation rounds over the
/// internal edges `E_C` of a single multi-cycle negative-edge SCC `C`, taking
/// `O(|C| * |E_C|)` worst-case time (with immediate early exit upon convergence).
/// Because program difference graphs are partitioned by Tarjan SCCs into
/// decoupled components and acyclic/simple-cycle/non-negative SCCs dispatch to
/// `O(|C|)` / `O((|C| + |E_C|) log |C|)` fast paths, sparse program graphs with
/// bounded coupled SCC size `|C| = O(1)` remain strictly `O((V + E) log V)` overall.
fn bellman_ford_scc(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
    local_idx: &[usize],
    potentials: &mut [Int],
) -> Result<(), DiffUnsatWitness> {
    let k = comp.len();
    let mut edges: Vec<(usize, usize, &Int)> = Vec::new();
    for (lu, &u) in comp.iter().enumerate() {
        for (v, w) in csr.outgoing(u) {
            if scc.component_of[v.index()] == cid {
                edges.push((lu, local_idx[v.index()], w));
            }
        }
    }

    let mut dist = vec![Int::zero(); k];
    let mut pred: Vec<Option<(usize, usize)>> = vec![None; k];
    for round in 0..k {
        let mut updated: Option<usize> = None;
        for (ei, &(lu, lv, w)) in edges.iter().enumerate() {
            let cand = dist[lu].add(w);
            if cand < dist[lv] {
                dist[lv] = cand;
                pred[lv] = Some((lu, ei));
                updated = Some(lv);
            }
        }
        let Some(last) = updated else {
            for (li, &u) in comp.iter().enumerate() {
                potentials[u.index()] = dist[li].clone();
            }
            return Ok(());
        };
        if round + 1 == k {
            return Err(extract_negative_cycle(comp, &edges, &pred, last));
        }
    }
    Ok(())
}

fn extract_negative_cycle(
    comp: &[NodeId],
    edges: &[(usize, usize, &Int)],
    pred: &[Option<(usize, usize)>],
    start: usize,
) -> DiffUnsatWitness {
    let mut cur = start;
    for _ in 0..comp.len() {
        if let Some((prev, _)) = pred[cur] {
            cur = prev;
        }
    }
    let anchor = cur;
    let mut rev_nodes: Vec<VarId> = Vec::new();
    let mut total_weight = Int::zero();
    while let Some((prev, ei)) = pred[cur] {
        rev_nodes.push(VarId(comp[prev].0));
        total_weight = total_weight.add(edges[ei].2);
        cur = prev;
        if cur == anchor {
            break;
        }
    }
    rev_nodes.reverse();
    DiffUnsatWitness::NegativeCycle {
        cycle: rev_nodes,
        total_weight,
    }
}

/// Propagates shortest-path potentials across all SCCs in topological order
/// (forward when `reverse_scc_order == true`, reverse otherwise).
pub(crate) fn propagate_scc_potentials(
    csr: &WeightedCsr,
    scc: &SccResult,
    schedule: &SccSchedule,
    reverse_scc_order: bool,
    dist: &mut [Option<Int>],
) {
    let total = scc.components.len();
    for step in 0..total {
        let comp_id = if reverse_scc_order {
            total - 1 - step
        } else {
            step
        };
        let cid = u32::try_from(comp_id).unwrap_or(u32::MAX);
        let comp = &scc.components[comp_id];
        match schedule.kinds[comp_id] {
            SccKind::Singleton => {}
            SccKind::SimpleCycle => relax_simple_cycle(csr, scc, cid, comp, dist),
            SccKind::NonNegative => relax_non_negative_dijkstra(csr, scc, cid, comp, dist),
            SccKind::Reweighted => {
                if let Some(pots) = &schedule.potentials {
                    relax_reweighted_dijkstra(csr, scc, cid, comp, pots, !reverse_scc_order, dist);
                }
            }
        }
        for &u in comp {
            let Some(du) = dist[u.index()].clone() else {
                continue;
            };
            for (v, w) in csr.outgoing(u) {
                if scc.component_of[v.index()] != cid {
                    relax_edge(dist, v.index(), du.add(w));
                }
            }
        }
    }
}

fn relax_simple_cycle(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
    dist: &mut [Option<Int>],
) {
    let mut cycle = Vec::with_capacity(comp.len());
    let mut cur = comp[0];
    for _ in 0..comp.len() {
        let mut next_edge = None;
        for (v, w) in csr.outgoing(cur) {
            if scc.component_of[v.index()] == cid {
                next_edge = Some((v, w));
                break;
            }
        }
        let Some((next_v, w)) = next_edge else {
            break;
        };
        cycle.push((cur, next_v, w));
        cur = next_v;
    }
    for _ in 0..2 {
        for &(u, v, w) in &cycle {
            if let Some(du) = &dist[u.index()] {
                let cand = du.add(w);
                relax_edge(dist, v.index(), cand);
            }
        }
    }
}

fn relax_non_negative_dijkstra(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
    dist: &mut [Option<Int>],
) {
    let mut heap: BinaryHeap<Reverse<(Int, NodeId)>> = BinaryHeap::new();
    for &u in comp {
        if let Some(du) = &dist[u.index()] {
            heap.push(Reverse((du.clone(), u)));
        }
    }
    while let Some(Reverse((d, u))) = heap.pop() {
        if dist[u.index()].as_ref().is_some_and(|cur| *cur < d) {
            continue;
        }
        for (v, w) in csr.outgoing(u) {
            if scc.component_of[v.index()] == cid {
                let cand = d.add(w);
                if relax_edge(dist, v.index(), cand.clone()) {
                    heap.push(Reverse((cand, v)));
                }
            }
        }
    }
}

/// Runs exact `O((|C| + |E_C|) log |C|)` Johnson-reweighted Dijkstra inside a
/// negative-edge SCC `comp` using certified potentials `pots` (`w + h[u] - h[v] >= 0`).
///
/// For forward edges (`is_rev == false`), shifted key is `dist[x] - h[x]`;
/// for reverse edges (`is_rev == true`), shifted key is `dist[x] + h[x]`.
fn relax_reweighted_dijkstra(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
    pots: &[Int],
    is_rev: bool,
    dist: &mut [Option<Int>],
) {
    let shift = |d: &Int, idx: usize| -> Int {
        if is_rev {
            d.add(&pots[idx])
        } else {
            d.sub(&pots[idx])
        }
    };
    let mut heap: BinaryHeap<Reverse<(Int, NodeId)>> = BinaryHeap::new();
    for &u in comp {
        if let Some(du) = &dist[u.index()] {
            heap.push(Reverse((shift(du, u.index()), u)));
        }
    }
    while let Some(Reverse((d_shift, u))) = heap.pop() {
        let Some(du) = dist[u.index()].clone() else {
            continue;
        };
        if shift(&du, u.index()) < d_shift {
            continue;
        }
        for (v, w) in csr.outgoing(u) {
            if scc.component_of[v.index()] == cid {
                let cand = du.add(w);
                if relax_edge(dist, v.index(), cand.clone()) {
                    heap.push(Reverse((shift(&cand, v.index()), v)));
                }
            }
        }
    }
}
