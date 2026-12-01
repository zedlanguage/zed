//! Mixed-weight SCC negative-cycle detection and Johnson potential computation
//! for [`crate::diff_scc`].
//!
//! Two-phase solver avoiding quadratic Bellman–Ford blowup on sparse mixed-weight SCCs:
//! 1. `O(|C| + |E_C|)` Tarjan SCC + topological pass on the non-positive subgraph
//!    `G_{<=0}`: immediately extracts an exact simple negative cycle whenever any
//!    `G_{<=0}` SCC contains a negative edge (e.g., negative-cycle-plus-chord),
//!    and computes exact `G_{<=0}` distances in one topological pass (resolving
//!    bidirectional ladders with `±1` opposite weights in `O(|C|)`).
//! 2. FIFO SPFA with Tarjan parent-subtree disassembly (BFCT) seeded solely from
//!    remaining violated edges, detecting mixed-sign negative cycles on first
//!    tree closure with exact witness extraction.

use std::collections::VecDeque;

use zed_ds::{DiGraph, NodeId, tarjan_scc};
use zed_num::Int;

use crate::constraint::VarId;
use crate::diff_graph::{DiffUnsatWitness, WeightedCsr};

const NONE: usize = usize::MAX;

struct LocalAdj<'a> {
    adj: Vec<Vec<(usize, &'a Int)>>,
    le0_edges: Vec<(usize, usize, &'a Int)>,
}

/// Solves a mixed-weight SCC `comp` for either valid Johnson potentials `dist`
/// (`dist[u] + w >= dist[v]` for every internal edge) or an exact negative cycle.
pub(crate) fn solve_mixed_scc(
    csr: &WeightedCsr,
    comp_of: &[u32],
    cid: u32,
    comp: &[NodeId],
    local_idx: &[usize],
    potentials: &mut [Int],
) -> Result<(), DiffUnsatWitness> {
    let k = comp.len();
    let local = build_local_adj(csr, comp_of, cid, comp, local_idx);
    let mut dist = vec![Int::zero(); k];

    // Phase 1: O(|C| + |E_C|) non-positive subgraph SCC check + DAG relaxation.
    propagate_non_positive_phase(comp, &local.le0_edges, &mut dist)?;

    // Phase 2: BFCT (FIFO SPFA + Tarjan subtree disassembly) from violated edges.
    run_bfct(comp, &local.adj, &mut dist)?;

    for (li, &u) in comp.iter().enumerate() {
        potentials[u.index()] = dist[li].clone();
    }
    Ok(())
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

struct BfctForest<'a> {
    parent: Vec<usize>,
    parent_w: Vec<Option<&'a Int>>,
    first_child: Vec<usize>,
    prev_sib: Vec<usize>,
    next_sib: Vec<usize>,
    in_queue: Vec<bool>,
    version: Vec<u64>,
    stack: Vec<usize>,
    visited: Vec<usize>,
}

impl<'a> BfctForest<'a> {
    fn new(k: usize) -> Self {
        Self {
            parent: vec![NONE; k],
            parent_w: vec![None; k],
            first_child: vec![NONE; k],
            prev_sib: vec![NONE; k],
            next_sib: vec![NONE; k],
            in_queue: vec![false; k],
            version: vec![0; k],
            stack: Vec::new(),
            visited: Vec::new(),
        }
    }

    fn detach(&mut self, node: usize) {
        let p = self.parent[node];
        if p == NONE {
            return;
        }
        let prev = self.prev_sib[node];
        let next = self.next_sib[node];
        if prev != NONE {
            self.next_sib[prev] = next;
        } else {
            self.first_child[p] = next;
        }
        if next != NONE {
            self.prev_sib[next] = prev;
        }
        self.parent[node] = NONE;
        self.parent_w[node] = None;
        self.prev_sib[node] = NONE;
        self.next_sib[node] = NONE;
    }

    fn attach(&mut self, node: usize, new_parent: usize, weight: &'a Int) {
        self.detach(node);
        self.parent[node] = new_parent;
        self.parent_w[node] = Some(weight);
        let head = self.first_child[new_parent];
        self.prev_sib[node] = NONE;
        self.next_sib[node] = head;
        if head != NONE {
            self.prev_sib[head] = node;
        }
        self.first_child[new_parent] = node;
    }

    /// Disassembles all proper descendants of `root`. Returns `true` if `target`
    /// lies in `root`'s subtree without mutating `parent` pointers so the exact
    /// cycle `root ->* target -> root` can be traced immediately.
    fn disassemble_subtree(&mut self, root: usize, target: usize) -> bool {
        self.stack.clear();
        self.visited.clear();
        let mut child = self.first_child[root];
        while child != NONE {
            self.stack.push(child);
            child = self.next_sib[child];
        }
        while let Some(x) = self.stack.pop() {
            if x == target {
                return true;
            }
            self.visited.push(x);
            let mut c = self.first_child[x];
            while c != NONE {
                self.stack.push(c);
                c = self.next_sib[c];
            }
        }
        let n = self.visited.len();
        for i in 0..n {
            let x = self.visited[i];
            self.detach(x);
            if self.in_queue[x] {
                self.in_queue[x] = false;
                self.version[x] = self.version[x].wrapping_add(1);
            }
        }
        false
    }

    fn enqueue(&mut self, queue: &mut VecDeque<(usize, u64)>, node: usize) {
        if !self.in_queue[node] {
            self.in_queue[node] = true;
            self.version[node] = self.version[node].wrapping_add(1);
            queue.push_back((node, self.version[node]));
        }
    }
}

fn run_bfct(
    comp: &[NodeId],
    adj: &[Vec<(usize, &Int)>],
    dist: &mut [Int],
) -> Result<(), DiffUnsatWitness> {
    let k = comp.len();
    let mut forest = BfctForest::new(k);
    let mut queue: VecDeque<(usize, u64)> = VecDeque::new();

    for (lu, edges) in adj.iter().enumerate() {
        if edges.iter().any(|&(lv, w)| dist[lu].add(w) < dist[lv]) {
            forest.enqueue(&mut queue, lu);
        }
    }

    while let Some((lu, ver)) = queue.pop_front() {
        if !forest.in_queue[lu] || forest.version[lu] != ver {
            continue;
        }
        forest.in_queue[lu] = false;
        let du = dist[lu].clone();
        for &(lv, w) in &adj[lu] {
            let cand = du.add(w);
            if cand >= dist[lv] {
                continue;
            }
            if forest.disassemble_subtree(lv, lu) {
                return Err(extract_bfct_cycle(comp, &forest, lu, lv, w));
            }
            forest.attach(lv, lu, w);
            dist[lv] = cand;
            forest.enqueue(&mut queue, lv);
        }
    }
    Ok(())
}

fn extract_bfct_cycle(
    comp: &[NodeId],
    forest: &BfctForest<'_>,
    closing_u: usize,
    closing_v: usize,
    closing_w: &Int,
) -> DiffUnsatWitness {
    let mut rev_nodes = Vec::new();
    let mut total_weight = closing_w.clone();
    let mut cur = closing_u;
    while cur != closing_v {
        rev_nodes.push(VarId(comp[cur].0));
        if let Some(w) = forest.parent_w[cur] {
            total_weight = total_weight.add(w);
        }
        let prev = forest.parent[cur];
        if prev == NONE {
            break;
        }
        cur = prev;
    }
    rev_nodes.push(VarId(comp[closing_v].0));
    rev_nodes.reverse();
    DiffUnsatWitness::NegativeCycle {
        cycle: rev_nodes,
        total_weight,
    }
}
