//! Mixed-weight SCC negative-cycle detection and Johnson potential computation
//! for [`crate::diff_scc`].
//!
//! Strictly `O(|C| + |E_C|)` per mixed-weight SCC:
//! 1. Tight equality-pair contraction (`u -> v` weight `w` and `v -> u` weight
//!    `-w`): detects length-2 and inconsistent equality-tree negative cycles
//!    immediately, and collapses every consistent equality component in
//!    `O(|C| + |E_C|)` (resolving arbitrary UTVPI/difference equality chains
//!    and cycles regardless of edge orientation).
//! 2. Undirected bidirectional-tree fast path on the contracted graph: resolves
//!    acyclic trees of non-negative bidirectional pairs (`lo <= x ± y <= hi`)
//!    in one `O(m)` BFS pass.
//! 3. Tarjan SCC + topological pass on the contracted non-positive subgraph
//!    `G'_{<=0}`, lifting any contracted negative cycle back into an exact
//!    simple negative cycle over original vertices.
//! 4. Single `O(|C| + |E_C|)` verification scan: if any contracted edge remains
//!    violated (`dist[u] + w < dist[v]`), returns
//!    [`DomainRefusal::coupled_dense_system`] deterministically instead of
//!    entering `Θ(|C| · |E_C|)` Bellman–Ford / SPFA relaxation.

use std::collections::VecDeque;

use zed_ds::{DiGraph, NodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_num::Int;

use crate::constraint::VarId;
use crate::diff_graph::{DiffUnsatWitness, WeightedCsr};
use crate::diff_scc::SccFailure;
use crate::refusal::DomainRefusal;

struct EqForest {
    comp_of: Vec<usize>,
    num_comps: usize,
    offset: Vec<Int>,
    parent: Vec<usize>,
    depth: Vec<usize>,
}

struct ContractedEdge {
    u: usize,
    v: usize,
    w: Int,
    orig_u: usize,
    orig_v: usize,
}

/// Solves a mixed-weight SCC `comp` in strictly `O(|C| + |E_C|)` for either
/// valid Johnson potentials (`dist[u] + w >= dist[v]` for every internal edge),
/// an exact simple negative cycle, or a deterministic structural refusal
/// [`DomainRefusal::coupled_dense_system`].
pub(crate) fn solve_mixed_scc(
    csr: &WeightedCsr,
    comp_of: &[u32],
    cid: u32,
    comp: &[NodeId],
    local_idx: &[usize],
    potentials: &mut [Int],
) -> Result<(), SccFailure> {
    let adj = build_local_adj(csr, comp_of, cid, comp, local_idx);
    let eq = build_eq_forest(comp, &adj).map_err(SccFailure::Witness)?;
    let contracted = contract_edges(comp, &adj, &eq).map_err(SccFailure::Witness)?;

    if eq.num_comps <= 1 {
        for (li, &u) in comp.iter().enumerate() {
            potentials[u.index()] = eq.offset[li].clone();
        }
        return Ok(());
    }

    let mut super_dist = vec![Int::zero(); eq.num_comps];
    let tree_solved = try_solve_bidir_tree(comp, &eq, &contracted, &mut super_dist)
        .map_err(SccFailure::Witness)?;
    if !tree_solved {
        propagate_contracted_le0(comp, &eq, &contracted, &mut super_dist)
            .map_err(SccFailure::Witness)?;
        if contracted
            .iter()
            .any(|e| super_dist[e.u].add(&e.w) < super_dist[e.v])
        {
            return Err(SccFailure::Refused(DomainRefusal::coupled_dense_system(
                "mixed-sign SCC not resolved by non-positive-subgraph pass",
            )));
        }
    }

    for (li, &u) in comp.iter().enumerate() {
        potentials[u.index()] = super_dist[eq.comp_of[li]].add(&eq.offset[li]);
    }
    Ok(())
}

fn build_local_adj<'a>(
    csr: &'a WeightedCsr,
    comp_of: &[u32],
    cid: u32,
    comp: &[NodeId],
    local_idx: &[usize],
) -> Vec<Vec<(usize, &'a Int)>> {
    let k = comp.len();
    let mut adj: Vec<Vec<(usize, &'a Int)>> = vec![Vec::new(); k];
    for (lu, &u) in comp.iter().enumerate() {
        for (v, w) in csr.outgoing(u) {
            if comp_of[v.index()] == cid {
                adj[lu].push((local_idx[v.index()], w));
            }
        }
    }
    adj
}

fn build_eq_forest(
    comp: &[NodeId],
    adj: &[Vec<(usize, &Int)>],
) -> Result<EqForest, DiffUnsatWitness> {
    let k = comp.len();
    let mut edge_w: FastHashMap<(usize, usize), &Int> = FastHashMap::default();
    for (lu, edges) in adj.iter().enumerate() {
        for &(lv, w) in edges {
            edge_w.insert((lu, lv), w);
        }
    }
    let mut eq_adj: Vec<Vec<(usize, &Int)>> = vec![Vec::new(); k];
    for (lu, edges) in adj.iter().enumerate() {
        for &(lv, w_uv) in edges {
            if lu < lv
                && let Some(&w_vu) = edge_w.get(&(lv, lu))
            {
                let sum = w_uv.add(w_vu);
                if sum.is_negative() {
                    return Err(DiffUnsatWitness::NegativeCycle {
                        cycle: vec![VarId(comp[lu].0), VarId(comp[lv].0)],
                        total_weight: sum,
                    });
                }
                if sum.is_zero() {
                    eq_adj[lu].push((lv, w_uv));
                    eq_adj[lv].push((lu, w_vu));
                }
            }
        }
    }
    bfs_eq_components(comp, &eq_adj)
}

fn bfs_eq_components(
    comp: &[NodeId],
    eq_adj: &[Vec<(usize, &Int)>],
) -> Result<EqForest, DiffUnsatWitness> {
    let k = comp.len();
    let mut comp_of = vec![usize::MAX; k];
    let mut offset = vec![Int::zero(); k];
    let mut parent = vec![0usize; k];
    let mut depth = vec![0usize; k];
    let mut num_comps = 0usize;
    let mut queue = VecDeque::new();

    for root in 0..k {
        if comp_of[root] != usize::MAX {
            continue;
        }
        let cid = num_comps;
        num_comps += 1;
        comp_of[root] = cid;
        parent[root] = root;
        depth[root] = 0;
        queue.push_back(root);
        while let Some(u) = queue.pop_front() {
            for &(v, w) in &eq_adj[u] {
                if comp_of[v] == usize::MAX {
                    comp_of[v] = cid;
                    parent[v] = u;
                    depth[v] = depth[u] + 1;
                    offset[v] = offset[u].add(w);
                    queue.push_back(v);
                } else {
                    let diff = offset[u].add(w).sub(&offset[v]);
                    if diff.is_negative() {
                        return Err(extract_eq_tree_cycle(comp, &parent, &depth, u, v, diff));
                    }
                    if diff.is_positive() {
                        return Err(extract_eq_tree_cycle(
                            comp,
                            &parent,
                            &depth,
                            v,
                            u,
                            diff.neg(),
                        ));
                    }
                }
            }
        }
    }
    Ok(EqForest {
        comp_of,
        num_comps,
        offset,
        parent,
        depth,
    })
}

fn contract_edges(
    comp: &[NodeId],
    adj: &[Vec<(usize, &Int)>],
    eq: &EqForest,
) -> Result<Vec<ContractedEdge>, DiffUnsatWitness> {
    let mut slot_of: FastHashMap<(usize, usize), usize> = FastHashMap::default();
    let mut out: Vec<ContractedEdge> = Vec::new();
    for (lu, edges) in adj.iter().enumerate() {
        let cu = eq.comp_of[lu];
        for &(lv, w) in edges {
            let cv = eq.comp_of[lv];
            let w_red = w.add(&eq.offset[lu]).sub(&eq.offset[lv]);
            if cu == cv {
                if w_red.is_negative() {
                    return Err(extract_eq_tree_cycle(
                        comp, &eq.parent, &eq.depth, lu, lv, w_red,
                    ));
                }
                continue;
            }
            if let Some(&idx) = slot_of.get(&(cu, cv)) {
                if w_red < out[idx].w {
                    out[idx] = ContractedEdge {
                        u: cu,
                        v: cv,
                        w: w_red,
                        orig_u: lu,
                        orig_v: lv,
                    };
                }
            } else {
                slot_of.insert((cu, cv), out.len());
                out.push(ContractedEdge {
                    u: cu,
                    v: cv,
                    w: w_red,
                    orig_u: lu,
                    orig_v: lv,
                });
            }
        }
    }
    Ok(out)
}

fn try_solve_bidir_tree(
    comp: &[NodeId],
    eq: &EqForest,
    edges: &[ContractedEdge],
    super_dist: &mut [Int],
) -> Result<bool, DiffUnsatWitness> {
    let m = eq.num_comps;
    if edges.len() != 2 * (m - 1) {
        return Ok(false);
    }
    let mut edge_idx: FastHashMap<(usize, usize), usize> = FastHashMap::default();
    for (i, e) in edges.iter().enumerate() {
        edge_idx.insert((e.u, e.v), i);
    }
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); m];
    for (i, e) in edges.iter().enumerate() {
        let Some(&rev_i) = edge_idx.get(&(e.v, e.u)) else {
            return Ok(false);
        };
        if e.u < e.v {
            let sum = e.w.add(&edges[rev_i].w);
            if sum.is_negative() {
                return Err(lift_contracted_cycle(comp, eq, &[i, rev_i], edges, sum));
            }
        }
        adj[e.u].push((e.v, i));
    }
    let mut seen = vec![false; m];
    seen[0] = true;
    let mut visited = 1usize;
    let mut queue = VecDeque::from([0usize]);
    while let Some(u) = queue.pop_front() {
        for &(v, ei) in &adj[u] {
            if !seen[v] {
                seen[v] = true;
                visited += 1;
                super_dist[v] = super_dist[u].add(&edges[ei].w);
                queue.push_back(v);
            }
        }
    }
    Ok(visited == m)
}

fn propagate_contracted_le0(
    comp: &[NodeId],
    eq: &EqForest,
    edges: &[ContractedEdge],
    super_dist: &mut [Int],
) -> Result<(), DiffUnsatWitness> {
    let m = eq.num_comps;
    let mut g_edges: Vec<(NodeId, NodeId)> = Vec::new();
    let mut le0_adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); m];
    let mut le0_indices: Vec<usize> = Vec::new();
    for (ei, e) in edges.iter().enumerate() {
        if !e.w.is_positive() {
            g_edges.push((
                NodeId(u32::try_from(e.u).unwrap_or(u32::MAX)),
                NodeId(u32::try_from(e.v).unwrap_or(u32::MAX)),
            ));
            le0_adj[e.u].push((e.v, ei));
            le0_indices.push(ei);
        }
    }

    let g = DiGraph::from_edges(m, &g_edges);
    let scc = tarjan_scc(&g);

    for &ei in &le0_indices {
        let e = &edges[ei];
        if e.w.is_negative() && scc.component_of[e.u] == scc.component_of[e.v] {
            return Err(extract_le0_negative_cycle(
                comp,
                eq,
                edges,
                &le0_adj,
                &scc.component_of,
                ei,
            ));
        }
    }

    for sub in scc.components.iter().rev() {
        if sub.len() > 1 {
            let mut min_d = super_dist[sub[0].index()].clone();
            for &node in &sub[1..] {
                if super_dist[node.index()] < min_d {
                    min_d = super_dist[node.index()].clone();
                }
            }
            for &node in sub {
                super_dist[node.index()] = min_d.clone();
            }
        }
        for &node in sub {
            let cu = node.index();
            let sub_id = scc.component_of[cu];
            let du = super_dist[cu].clone();
            for &(cv, ei) in &le0_adj[cu] {
                if scc.component_of[cv] != sub_id {
                    let cand = du.add(&edges[ei].w);
                    if cand < super_dist[cv] {
                        super_dist[cv] = cand;
                    }
                }
            }
        }
    }
    Ok(())
}

fn extract_le0_negative_cycle(
    comp: &[NodeId],
    eq: &EqForest,
    edges: &[ContractedEdge],
    le0_adj: &[Vec<(usize, usize)>],
    sub_of: &[u32],
    neg_ei: usize,
) -> DiffUnsatWitness {
    let neg_e = &edges[neg_ei];
    let target_scc = sub_of[neg_e.u];
    let m = eq.num_comps;
    let mut bfs_prev: Vec<Option<(usize, usize)>> = vec![None; m];
    let mut seen = vec![false; m];
    let mut queue = VecDeque::new();
    seen[neg_e.v] = true;
    queue.push_back(neg_e.v);

    while let Some(u) = queue.pop_front() {
        if u == neg_e.u {
            break;
        }
        for &(v, ei) in &le0_adj[u] {
            if sub_of[v] == target_scc && !seen[v] {
                seen[v] = true;
                bfs_prev[v] = Some((u, ei));
                queue.push_back(v);
            }
        }
    }

    let mut rev_edges = vec![neg_ei];
    let mut total_weight = neg_e.w.clone();
    let mut cur = neg_e.u;
    while cur != neg_e.v {
        let Some((prev, ei)) = bfs_prev[cur] else {
            break;
        };
        rev_edges.push(ei);
        total_weight = total_weight.add(&edges[ei].w);
        cur = prev;
    }
    rev_edges.reverse();
    lift_contracted_cycle(comp, eq, &rev_edges, edges, total_weight)
}

fn tree_path(parent: &[usize], depth: &[usize], start: usize, end: usize) -> Vec<usize> {
    let (mut a, mut b) = (start, end);
    let mut up_start = Vec::new();
    let mut up_end = Vec::new();
    while depth[a] > depth[b] {
        up_start.push(a);
        a = parent[a];
    }
    while depth[b] > depth[a] {
        up_end.push(b);
        b = parent[b];
    }
    while a != b {
        up_start.push(a);
        a = parent[a];
        up_end.push(b);
        b = parent[b];
    }
    up_start.push(a);
    up_start.extend(up_end.into_iter().rev());
    up_start
}

fn extract_eq_tree_cycle(
    comp: &[NodeId],
    parent: &[usize],
    depth: &[usize],
    from: usize,
    to: usize,
    total_weight: Int,
) -> DiffUnsatWitness {
    let cycle = tree_path(parent, depth, to, from)
        .into_iter()
        .map(|li| VarId(comp[li].0))
        .collect();
    DiffUnsatWitness::NegativeCycle {
        cycle,
        total_weight,
    }
}

fn lift_contracted_cycle(
    comp: &[NodeId],
    eq: &EqForest,
    edge_seq: &[usize],
    edges: &[ContractedEdge],
    total_weight: Int,
) -> DiffUnsatWitness {
    let t = edge_seq.len();
    let mut cycle = Vec::new();
    for i in 0..t {
        let prev_e = &edges[edge_seq[(i + t - 1) % t]];
        let cur_e = &edges[edge_seq[i]];
        for li in tree_path(&eq.parent, &eq.depth, prev_e.orig_v, cur_e.orig_u) {
            cycle.push(VarId(comp[li].0));
        }
    }
    DiffUnsatWitness::NegativeCycle {
        cycle,
        total_weight,
    }
}
