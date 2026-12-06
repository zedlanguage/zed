//! Strictly iterative `O(V + E)` spanning-forest index with `O(1)` component
//! & depth queries and `O(path_len)` LCA path extraction (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use super::super::core::EGraph;
use super::super::node::ENodeId;
use super::super::proof::{ProofEdgeId, ProofStep};

const NO_COMPONENT: u32 = u32::MAX;

/// Flat CSR rooted spanning-forest index built once over [`EGraph::proof_edges`].
#[derive(Clone, Debug)]
pub struct ProofTreeIndex {
    node_count: usize,
    component: Vec<u32>,
    depth: Vec<u32>,
    parent: Vec<ENodeId>,
    parent_step: Vec<ProofStep>,
    adj_offsets: Vec<u32>,
    adj_edges: Vec<(ENodeId, ProofStep)>,
}

impl ProofTreeIndex {
    /// Builds the rooted spanning-forest index in strictly iterative `O(V + E)` time.
    #[must_use]
    pub fn build(eg: &EGraph) -> Self {
        let n = eg.raw_nodes.len();
        let edges = eg.proof_edges();
        let (adj_offsets, adj_edges) = build_csr(n, edges);
        let mut component = vec![NO_COMPONENT; n];
        let mut depth = vec![0u32; n];
        let mut parent: Vec<ENodeId> = (0..n)
            .map(|i| ENodeId(u32::try_from(i).unwrap_or(u32::MAX)))
            .collect();
        let mut parent_step = vec![
            ProofStep {
                edge_id: ProofEdgeId(0),
                forward: true,
            };
            n
        ];

        let mut stack: Vec<usize> = Vec::new();
        for start in 0..n {
            if component[start] != NO_COMPONENT {
                continue;
            }
            let comp_id = u32::try_from(start).unwrap_or(u32::MAX);
            component[start] = comp_id;
            depth[start] = 0;
            stack.push(start);
            while let Some(u) = stack.pop() {
                let lo = adj_offsets[u] as usize;
                let hi = adj_offsets[u + 1] as usize;
                for &(v_id, step_u_to_v) in &adj_edges[lo..hi] {
                    let v = v_id.0 as usize;
                    if component[v] != NO_COMPONENT {
                        continue;
                    }
                    component[v] = comp_id;
                    depth[v] = depth[u].saturating_add(1);
                    parent[v] = ENodeId(u32::try_from(u).unwrap_or(u32::MAX));
                    parent_step[v] = ProofStep {
                        edge_id: step_u_to_v.edge_id,
                        forward: !step_u_to_v.forward,
                    };
                    stack.push(v);
                }
            }
        }

        Self {
            node_count: n,
            component,
            depth,
            parent,
            parent_step,
            adj_offsets,
            adj_edges,
        }
    }

    /// Returns the number of indexed e-nodes.
    #[must_use]
    #[inline]
    pub const fn node_count(&self) -> usize {
        self.node_count
    }

    /// Returns `true` iff `a` and `b` lie in the same proof-forest connected component (`O(1)`).
    #[must_use]
    #[inline]
    pub fn same_component(&self, a: ENodeId, b: ENodeId) -> bool {
        let ai = a.0 as usize;
        let bi = b.0 as usize;
        ai < self.node_count && bi < self.node_count && self.component[ai] == self.component[bi]
    }

    /// Returns the depth of `node` in its rooted proof tree (`O(1)`).
    #[must_use]
    #[inline]
    pub fn depth(&self, node: ENodeId) -> u32 {
        self.depth.get(node.0 as usize).copied().unwrap_or(0)
    }

    /// Extracts the unique oriented [`ProofStep`] path from `src` to `dst` in
    /// strictly iterative `O(path_len)` time with zero graph-wide BFS.
    #[must_use]
    pub fn explain_lca(&self, src: ENodeId, dst: ENodeId) -> Option<Vec<ProofStep>> {
        if !self.same_component(src, dst) {
            return None;
        }
        if src == dst {
            return Some(Vec::new());
        }
        let mut up = Vec::new();
        let mut down = Vec::new();
        let mut u = src;
        let mut v = dst;
        while self.depth[u.0 as usize] > self.depth[v.0 as usize] {
            up.push(self.parent_step[u.0 as usize]);
            u = self.parent[u.0 as usize];
        }
        while self.depth[v.0 as usize] > self.depth[u.0 as usize] {
            down.push(self.parent_step[v.0 as usize]);
            v = self.parent[v.0 as usize];
        }
        while u != v {
            up.push(self.parent_step[u.0 as usize]);
            u = self.parent[u.0 as usize];
            down.push(self.parent_step[v.0 as usize]);
            v = self.parent[v.0 as usize];
        }
        up.reserve(down.len());
        for step in down.into_iter().rev() {
            up.push(ProofStep {
                edge_id: step.edge_id,
                forward: !step.forward,
            });
        }
        Some(up)
    }

    /// Returns `true` iff `src` and `dst` are connected exclusively by proof edges
    /// strictly older than `limit_edge_id` (`edge_id.0 < limit_edge_id`), with zero heap allocation.
    #[must_use]
    pub fn path_max_edge_below(&self, src: ENodeId, dst: ENodeId, limit_edge_id: u32) -> bool {
        if src == dst {
            return (src.0 as usize) < self.node_count;
        }
        if !self.same_component(src, dst) {
            return false;
        }
        let mut u = src;
        let mut v = dst;
        while self.depth[u.0 as usize] > self.depth[v.0 as usize] {
            if self.parent_step[u.0 as usize].edge_id.0 >= limit_edge_id {
                return false;
            }
            u = self.parent[u.0 as usize];
        }
        while self.depth[v.0 as usize] > self.depth[u.0 as usize] {
            if self.parent_step[v.0 as usize].edge_id.0 >= limit_edge_id {
                return false;
            }
            v = self.parent[v.0 as usize];
        }
        while u != v {
            if self.parent_step[u.0 as usize].edge_id.0 >= limit_edge_id
                || self.parent_step[v.0 as usize].edge_id.0 >= limit_edge_id
            {
                return false;
            }
            u = self.parent[u.0 as usize];
            v = self.parent[v.0 as usize];
        }
        true
    }

    /// Collects all e-nodes reachable from `seed` traversing ONLY spanning-forest
    /// edges strictly older than `limit_edge_id` (zero hash sets because each component is a tree).
    #[must_use]
    pub fn component_nodes_below(&self, seed: ENodeId, limit_edge_id: u32) -> Vec<ENodeId> {
        if (seed.0 as usize) >= self.node_count {
            return Vec::new();
        }
        let mut out = vec![seed];
        let mut stack = vec![(seed, seed)];
        while let Some((cur, prev)) = stack.pop() {
            let ci = cur.0 as usize;
            let lo = self.adj_offsets[ci] as usize;
            let hi = self.adj_offsets[ci + 1] as usize;
            for &(next, step) in &self.adj_edges[lo..hi] {
                if next == prev || step.edge_id.0 >= limit_edge_id {
                    continue;
                }
                out.push(next);
                stack.push((next, cur));
            }
        }
        out
    }
}

fn build_csr(
    node_count: usize,
    edges: &[super::super::proof::ProofEdge],
) -> (Vec<u32>, Vec<(ENodeId, ProofStep)>) {
    let mut deg = vec![0u32; node_count];
    for e in edges {
        let li = e.lhs.0 as usize;
        let ri = e.rhs.0 as usize;
        if li < node_count && ri < node_count {
            deg[li] = deg[li].saturating_add(1);
            deg[ri] = deg[ri].saturating_add(1);
        }
    }
    let mut offsets = vec![0u32; node_count + 1];
    for i in 0..node_count {
        offsets[i + 1] = offsets[i].saturating_add(deg[i]);
    }
    let total = offsets[node_count] as usize;
    let mut cursor = offsets[..node_count].to_vec();
    let mut adj = vec![
        (
            ENodeId(0),
            ProofStep {
                edge_id: ProofEdgeId(0),
                forward: true,
            }
        );
        total
    ];
    for e in edges {
        let li = e.lhs.0 as usize;
        let ri = e.rhs.0 as usize;
        if li < node_count && ri < node_count {
            let lp = cursor[li] as usize;
            cursor[li] += 1;
            adj[lp] = (
                e.rhs,
                ProofStep {
                    edge_id: e.id,
                    forward: true,
                },
            );
            let rp = cursor[ri] as usize;
            cursor[ri] += 1;
            adj[rp] = (
                e.lhs,
                ProofStep {
                    edge_id: e.id,
                    forward: false,
                },
            );
        }
    }
    (offsets, adj)
}
