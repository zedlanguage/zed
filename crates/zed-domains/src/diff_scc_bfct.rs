//! Mixed-weight SCC negative-cycle detection and Johnson potential computation
//! for [`crate::diff_scc`].
//!
//! Strictly `O(|C| + |E_C|)` per mixed-weight SCC:
//! 1. Tarjan SCC + topological pass on the non-positive subgraph `G_{<=0}`:
//!    immediately extracts an exact simple negative cycle whenever any `G_{<=0}`
//!    SCC contains a negative edge (e.g., negative-cycle-plus-chord), and
//!    computes exact `G_{<=0}` potentials in one topological pass (resolving
//!    bidirectional `±c` ladders and sparse mixed SCCs whose positive edges
//!    remain satisfied).
//! 2. Single `O(|C| + |E_C|)` verification pass over all internal edges: if any
//!    internal edge remains violated (`dist[u] + w < dist[v]`), returns
//!    [`DomainRefusal::coupled_dense_system`] deterministically instead of
//!    entering `Θ(|C| · |E_C|)` Bellman–Ford / SPFA relaxation.

use std::collections::VecDeque;

use zed_ds::{DiGraph, NodeId, tarjan_scc};
use zed_num::Int;

use crate::constraint::VarId;
use crate::diff_graph::{DiffUnsatWitness, WeightedCsr};
use crate::diff_scc::SccFailure;
use crate::refusal::DomainRefusal;

struct LocalAdj<'a> {
    adj: Vec<Vec<(usize, &'a Int)>>,
    le0_edges: Vec<(usize, usize, &'a Int)>,
}

/// Solves a mixed-weight SCC `comp` in strictly `O(|C| + |E_C|)` for either
/// valid Johnson potentials `dist` (`dist[u] + w >= dist[v]` for every internal
/// edge), an exact negative cycle in `G_{<=0}`, or a deterministic structural
/// refusal [`DomainRefusal::coupled_dense_system`].
pub(crate) fn solve_mixed_scc(
    csr: &WeightedCsr,
    comp_of: &[u32],
    cid: u32,
    comp: &[NodeId],
    local_idx: &[usize],
    potentials: &mut [Int],
) -> Result<(), SccFailure> {
    let k = comp.len();
    let local = build_local_adj(csr, comp_of, cid, comp, local_idx);
    let mut dist = vec![Int::zero(); k];

    // Phase 1: O(|C| + |E_C|) non-positive subgraph SCC check + DAG relaxation.
    propagate_non_positive_phase(comp, &local.le0_edges, &mut dist).map_err(SccFailure::Witness)?;

    // Single O(|C| + |E_C|) validation scan: refuse coupled mixed-sign SCCs
    // that are not resolved by the linear non-positive-subgraph pass.
    if has_violated_internal_edge(&local.adj, &dist) {
        return Err(SccFailure::Refused(DomainRefusal::coupled_dense_system(
            "mixed-sign SCC not resolved by non-positive-subgraph pass",
        )));
    }

    for (li, &u) in comp.iter().enumerate() {
        potentials[u.index()] = dist[li].clone();
    }
    Ok(())
}

fn has_violated_internal_edge(adj: &[Vec<(usize, &Int)>], dist: &[Int]) -> bool {
    for (lu, edges) in adj.iter().enumerate() {
        for &(lv, w) in edges {
            if dist[lu].add(w) < dist[lv] {
                return true;
            }
        }
    }
    false
}

fn build_local_adj<'a>(
    csr: &'a WeightedCsr,
    comp_of: &[u32],
    cid: u32,
    comp: &[NodeId],
    local_idx: &[usize],
) -> LocalAdj<'a> {
    let k = comp.len();
    let mut adj: Vec<Vec<(usize, &'a Int)>> = vec![Vec::new(); k];
    let mut le0_edges: Vec<(usize, usize, &'a Int)> = Vec::new();
    for (lu, &u) in comp.iter().enumerate() {
        for (v, w) in csr.outgoing(u) {
            if comp_of[v.index()] == cid {
                let lv = local_idx[v.index()];
                adj[lu].push((lv, w));
                if !w.is_positive() {
                    le0_edges.push((lu, lv, w));
                }
            }
        }
    }
    LocalAdj { adj, le0_edges }
}

fn propagate_non_positive_phase(
    comp: &[NodeId],
    le0_edges: &[(usize, usize, &Int)],
    dist: &mut [Int],
) -> Result<(), DiffUnsatWitness> {
    let k = comp.len();
    let mut g_edges: Vec<(NodeId, NodeId)> = Vec::with_capacity(le0_edges.len());
    let mut le0_adj: Vec<Vec<(usize, &Int)>> = vec![Vec::new(); k];
    for &(lu, lv, w) in le0_edges {
        g_edges.push((
            NodeId(u32::try_from(lu).unwrap_or(u32::MAX)),
            NodeId(u32::try_from(lv).unwrap_or(u32::MAX)),
        ));
        le0_adj[lu].push((lv, w));
    }

    let g = DiGraph::from_edges(k, &g_edges);
    let scc = tarjan_scc(&g);

    // Check whether any G_{<=0} SCC contains a strictly negative internal edge.
    for &(lu, lv, w) in le0_edges {
        if w.is_negative() && scc.component_of[lu] == scc.component_of[lv] {
            return Err(extract_le0_negative_cycle(
                comp,
                &le0_adj,
                &scc.component_of,
                lu,
                lv,
                w,
            ));
        }
    }

    // Topological relaxation (reverse Tarjan order): every intra-SCC edge has weight 0.
    for sub in scc.components.iter().rev() {
        if sub.len() > 1 {
            let mut min_d = dist[sub[0].index()].clone();
            for &node in &sub[1..] {
                if dist[node.index()] < min_d {
                    min_d = dist[node.index()].clone();
                }
            }
            for &node in sub {
                dist[node.index()] = min_d.clone();
            }
        }
        for &node in sub {
            let lu = node.index();
            let sub_id = scc.component_of[lu];
            let du = dist[lu].clone();
            for &(lv, w) in &le0_adj[lu] {
                if scc.component_of[lv] != sub_id {
                    let cand = du.add(w);
                    if cand < dist[lv] {
                        dist[lv] = cand;
                    }
                }
            }
        }
    }
    Ok(())
}

fn extract_le0_negative_cycle(
    comp: &[NodeId],
    le0_adj: &[Vec<(usize, &Int)>],
    sub_of: &[u32],
    neg_u: usize,
    neg_v: usize,
    neg_w: &Int,
) -> DiffUnsatWitness {
    let target_scc = sub_of[neg_u];
    let k = comp.len();
    let mut bfs_prev: Vec<Option<(usize, &Int)>> = vec![None; k];
    let mut seen = vec![false; k];
    let mut queue = VecDeque::new();
    seen[neg_v] = true;
    queue.push_back(neg_v);

    while let Some(u) = queue.pop_front() {
        if u == neg_u {
            break;
        }
        for &(v, w) in &le0_adj[u] {
            if sub_of[v] == target_scc && !seen[v] {
                seen[v] = true;
                bfs_prev[v] = Some((u, w));
                queue.push_back(v);
            }
        }
    }

    let mut rev_nodes = Vec::new();
    let mut total_weight = neg_w.clone();
    let mut cur = neg_u;
    while cur != neg_v {
        rev_nodes.push(VarId(comp[cur].0));
        let Some((prev, w)) = bfs_prev[cur] else {
            break;
        };
        total_weight = total_weight.add(w);
        cur = prev;
    }
    rev_nodes.push(VarId(comp[neg_v].0));
    rev_nodes.reverse();
    DiffUnsatWitness::NegativeCycle {
        cycle: rev_nodes,
        total_weight,
    }
}
