//! Iterative Lengauer-Tarjan dominator tree and dominance frontiers.
//!
//! Reference: T. Lengauer and R. E. Tarjan, "A fast algorithm for finding
//! dominators in a flowgraph", ACM TOPLAS 1(1), 1979, pp. 121-141,
//! doi:10.1145/357062.357071 (balanced link-eval variant, Appendix B),
//! paired with Cooper-Harvey-Kennedy Figure 5 dominance frontiers.
//!
//! Complexity: `O((V + E) alpha(V, E))` worst-case dominator computation with
//! zero recursion (explicit DFS and path-compression stacks), flat intrusive
//! buckets, and `O(1)` `dominates(a, b)` queries via iterative Euler tour
//! `(tin, tout)` timestamps on the dominator tree.

use crate::{DiGraph, DsError, NodeId};

/// Precomputed dominator tree for vertices reachable from `entry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dominators {
    entry: NodeId,
    /// Structural fingerprint of the graph passed to [`Self::compute`], used to
    /// guard [`Self::dom_frontiers`] against unrelated graphs.
    graph_fp: u64,
    /// `idom[u] = Some(p)` for reachable `u != entry`; `None` for `entry` and unreachable nodes.
    idom: Vec<Option<NodeId>>,
    /// `reachable[u]` is `true` iff `u` is reachable from `entry`.
    reachable: Vec<bool>,
    /// Euler entry/exit timestamps on the dominator tree for `O(1)` dominance checks.
    tin: Vec<u32>,
    tout: Vec<u32>,
    /// CSR dominator tree children (`dom_offsets[u]..dom_offsets[u + 1]`).
    dom_offsets: Vec<u32>,
    dom_children: Vec<NodeId>,
}

impl Dominators {
    /// Computes the dominator tree of `g` rooted at `entry` without recursion
    /// in `O((V + E) alpha(V, E))` worst-case time.
    pub fn compute(g: &DiGraph, entry: NodeId) -> Result<Self, DsError> {
        let n = g.node_count();
        if entry.index() >= n {
            return Err(DsError::NodeOutOfBounds {
                node: entry,
                node_count: n,
            });
        }
        let graph_fp = graph_fingerprint(g);

        // Step 1: iterative DFS preorder (`vertex[1] == entry`, 1-indexed DFS numbers).
        let (dfn, vertex, parent, reachable) = compute_dfs_preorder(g, entry);
        let k = vertex.len() - 1;

        // Step 2: predecessors via CSR transpose (`O(V + E)`).
        let preds = g.reverse();

        // Step 3: balanced Lengauer-Tarjan semi-dominators and immediate dominators.
        let idom_dfn = solve_lengauer_tarjan(k, &dfn, &vertex, &parent, &preds);

        // Step 4: map immediate dominators to CSR dom tree and run Euler tour for O(1) queries.
        let (idom, dom_offsets, dom_children) = build_dom_tree_csr(n, &vertex, &idom_dfn);
        let (tin, tout) = compute_euler_tour(n, entry, &dom_offsets, &dom_children);

        Ok(Self {
            entry,
            graph_fp,
            idom,
            reachable,
            tin,
            tout,
            dom_offsets,
            dom_children,
        })
    }

    /// Returns the entry root vertex.
    #[must_use]
    pub const fn entry(&self) -> NodeId {
        self.entry
    }

    /// Returns `true` when `u` is reachable from `entry`.
    #[must_use]
    #[inline]
    pub fn is_reachable(&self, u: NodeId) -> bool {
        self.reachable.get(u.index()).copied().unwrap_or(false)
    }

    /// Returns the immediate dominator of `u`, or `None` for `entry` and unreachable nodes.
    #[must_use]
    #[inline]
    pub fn idom(&self, u: NodeId) -> Option<NodeId> {
        self.idom.get(u.index()).copied().flatten()
    }

    /// Returns `true` iff `a` dominates `b` (`a dom b`), in `O(1)`.
    #[must_use]
    #[inline]
    pub fn dominates(&self, a: NodeId, b: NodeId) -> bool {
        if !self.is_reachable(a) || !self.is_reachable(b) {
            return false;
        }
        let ai = a.index();
        let bi = b.index();
        self.tin[ai] <= self.tin[bi] && self.tout[bi] <= self.tout[ai]
    }

    /// Returns `true` iff `a` strictly dominates `b` (`a dom b && a != b`), in `O(1)`.
    #[must_use]
    pub fn strictly_dominates(&self, a: NodeId, b: NodeId) -> bool {
        a != b && self.dominates(a, b)
    }

    /// Returns the direct children of `u` in the dominator tree in `O(1)`.
    #[must_use]
    pub fn dom_children(&self, u: NodeId) -> &[NodeId] {
        let idx = u.index();
        if idx >= self.idom.len() {
            return &[];
        }
        let start = self.dom_offsets[idx] as usize;
        let end = self.dom_offsets[idx + 1] as usize;
        &self.dom_children[start..end]
    }

    /// Builds a standalone [`DiGraph`] representing the dominator tree.
    #[must_use]
    pub fn dom_tree(&self) -> DiGraph {
        let n = self.idom.len();
        let mut edges = Vec::with_capacity(self.dom_children.len());
        for (idx, &parent) in self.idom.iter().enumerate() {
            if let Some(p) = parent {
                edges.push((p, NodeId(u32::try_from(idx).unwrap_or(u32::MAX))));
            }
        }
        DiGraph::from_edges(n, &edges)
    }

    /// Computes dominance frontiers `DF[u]` for every vertex `u` of `g` using
    /// Cooper-Harvey-Kennedy Figure 5 with duplicate-walk pruning, returning
    /// sorted deduplicated frontier lists in output-sensitive `O(V + E + sum |DF[u]|)`
    /// time and memory.
    ///
    /// Returns empty frontiers without panicking if `g` does not match the graph
    /// from which `self` was computed.
    #[must_use]
    pub fn dom_frontiers(&self, g: &DiGraph) -> Vec<Vec<NodeId>> {
        let n = g.node_count();
        let mut frontiers = vec![Vec::new(); n];
        if n != self.idom.len() || graph_fingerprint(g) != self.graph_fp {
            return frontiers;
        }
        let preds = g.reverse();

        // Because `b` iterates in strictly ascending `NodeId` order and any
        // runner `r` already holding `b` at the back of `frontiers[r]` has
        // already walked its entire `idom` ancestor suffix up to `stop`,
        // stopping on `frontiers[r].last() == Some(&b)` yields exact sorted
        // unique frontier lists with zero duplicate pushes and zero post-sort.
        for b in g.nodes() {
            if !self.is_reachable(b) {
                continue;
            }
            let b_preds = preds.successors(b);
            let reachable_pred_count = b_preds.iter().filter(|&&p| self.is_reachable(p)).count();
            // Cooper-Harvey-Kennedy Fig. 5 assumes a virtual `START -> entry` edge,
            // so `entry` with 1 reachable back-edge is already a join point.
            if reachable_pred_count == 0 || (b != self.entry && reachable_pred_count < 2) {
                continue;
            }
            let stop = self.idom(b);
            for &p in b_preds {
                if !self.is_reachable(p) {
                    continue;
                }
                let mut runner = Some(p);
                while let Some(r) = runner {
                    if Some(r) == stop || r.index() >= n {
                        break;
                    }
                    let df = &mut frontiers[r.index()];
                    if df.last() == Some(&b) {
                        break;
                    }
                    df.push(b);
                    runner = self.idom(r);
                }
            }
        }
        frontiers
    }
}

fn graph_fingerprint(g: &DiGraph) -> u64 {
    const K: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut h = (g.node_count() as u64).wrapping_mul(K).rotate_left(17) ^ (g.edge_count() as u64);
    for u in g.nodes() {
        let succs = g.successors(u);
        h = (h ^ (u64::from(u.0) | ((succs.len() as u64) << 32)))
            .wrapping_mul(K)
            .rotate_left(27);
        for &v in succs {
            h = (h ^ u64::from(v.0)).wrapping_mul(K).rotate_left(23);
        }
    }
    h
}

/// Iterative DFS preorder numbering (`1..=k`) with 0-sentinel at index 0.
fn compute_dfs_preorder(
    g: &DiGraph,
    entry: NodeId,
) -> (Vec<u32>, Vec<NodeId>, Vec<u32>, Vec<bool>) {
    let n = g.node_count();
    let mut dfn = vec![0u32; n];
    let mut reachable = vec![false; n];
    let mut vertex = Vec::with_capacity(n + 1);
    let mut parent = Vec::with_capacity(n + 1);
    vertex.push(NodeId(0));
    parent.push(0);

    dfn[entry.index()] = 1;
    reachable[entry.index()] = true;
    vertex.push(entry);
    parent.push(0);

    let mut stack: Vec<(NodeId, u32, usize)> = Vec::with_capacity(n.min(64));
    stack.push((entry, 1, 0));
    while let Some(&mut (u, u_dfn, ref mut edge_idx)) = stack.last_mut() {
        let succs = g.successors(u);
        if *edge_idx < succs.len() {
            let v = succs[*edge_idx];
            *edge_idx += 1;
            if dfn[v.index()] == 0 {
                let v_dfn = u32::try_from(vertex.len()).unwrap_or(u32::MAX);
                dfn[v.index()] = v_dfn;
                reachable[v.index()] = true;
                vertex.push(v);
                parent.push(u_dfn);
                stack.push((v, v_dfn, 0));
            }
        } else {
            stack.pop();
        }
    }

    (dfn, vertex, parent, reachable)
}

/// Balanced Lengauer-Tarjan link-eval forest state (1-indexed `1..=k`, `0` = null).
struct LtForest {
    semi: Vec<u32>,
    ancestor: Vec<u32>,
    label: Vec<u32>,
    size: Vec<u32>,
    child: Vec<u32>,
    path_buf: Vec<u32>,
}

impl LtForest {
    fn new(k: usize) -> Self {
        let len = k + 1;
        let semi: Vec<u32> = (0..len)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        let label = semi.clone();
        let mut size = vec![1u32; len];
        size[0] = 0;
        Self {
            semi,
            ancestor: vec![0u32; len],
            label,
            size,
            child: vec![0u32; len],
            path_buf: Vec::new(),
        }
    }

    fn compress(&mut self, v: u32) {
        self.path_buf.clear();
        let mut cur = v;
        while self.ancestor[self.ancestor[cur as usize] as usize] != 0 {
            self.path_buf.push(cur);
            cur = self.ancestor[cur as usize];
        }
        while let Some(x) = self.path_buf.pop() {
            let anc = self.ancestor[x as usize] as usize;
            let anc_lbl = self.label[anc];
            let x_lbl = self.label[x as usize];
            if self.semi[anc_lbl as usize] < self.semi[x_lbl as usize] {
                self.label[x as usize] = anc_lbl;
            }
            self.ancestor[x as usize] = self.ancestor[anc];
        }
    }

    fn eval(&mut self, v: u32) -> u32 {
        if self.ancestor[v as usize] == 0 {
            self.label[v as usize]
        } else {
            self.compress(v);
            let anc = self.ancestor[v as usize] as usize;
            let anc_lbl = self.label[anc];
            let v_lbl = self.label[v as usize];
            if self.semi[anc_lbl as usize] >= self.semi[v_lbl as usize] {
                v_lbl
            } else {
                anc_lbl
            }
        }
    }

    fn link(&mut self, v: u32, w: u32) {
        let mut s = w;
        let w_semi = self.semi[self.label[w as usize] as usize];
        while w_semi < self.semi[self.label[self.child[s as usize] as usize] as usize] {
            let cs = self.child[s as usize];
            let ccs = self.child[cs as usize];
            if lt_should_flatten(
                self.size[s as usize],
                self.size[cs as usize],
                self.size[ccs as usize],
            ) {
                self.ancestor[cs as usize] = s;
                self.child[s as usize] = ccs;
            } else {
                self.size[cs as usize] = self.size[s as usize];
                self.ancestor[s as usize] = cs;
                s = cs;
            }
        }
        self.label[s as usize] = self.label[w as usize];
        self.size[v as usize] = self.size[v as usize].saturating_add(self.size[w as usize]);
        if lt_should_swap_child(self.size[v as usize], self.size[w as usize]) {
            std::mem::swap(&mut s, &mut self.child[v as usize]);
        }
        while s != 0 {
            self.ancestor[s as usize] = v;
            s = self.child[s as usize];
        }
    }
}

#[inline]
fn lt_should_flatten(size_s: u32, size_cs: u32, size_ccs: u32) -> bool {
    u64::from(size_s) + u64::from(size_ccs) >= 2 * u64::from(size_cs)
}

#[inline]
fn lt_should_swap_child(size_v: u32, size_w: u32) -> bool {
    u64::from(size_v) < 2 * u64::from(size_w)
}

fn solve_lengauer_tarjan(
    k: usize,
    dfn: &[u32],
    vertex: &[NodeId],
    parent: &[u32],
    preds: &DiGraph,
) -> Vec<u32> {
    let mut lt = LtForest::new(k);
    let mut dom = vec![0u32; k + 1];
    let mut bucket_head = vec![0u32; k + 1];
    let mut bucket_next = vec![0u32; k + 1];

    for w in (2..=k).rev() {
        let w_u32 = u32::try_from(w).unwrap_or(u32::MAX);
        for &p_node in preds.successors(vertex[w]) {
            let v = dfn[p_node.index()];
            if v == 0 {
                continue;
            }
            let u = lt.eval(v);
            if lt.semi[u as usize] < lt.semi[w] {
                lt.semi[w] = lt.semi[u as usize];
            }
        }
        let s = lt.semi[w] as usize;
        bucket_next[w] = bucket_head[s];
        bucket_head[s] = w_u32;

        let pw = parent[w];
        lt.link(pw, w_u32);

        let mut cur = bucket_head[pw as usize];
        bucket_head[pw as usize] = 0;
        while cur != 0 {
            let next = bucket_next[cur as usize];
            let u = lt.eval(cur);
            dom[cur as usize] = if lt.semi[u as usize] < lt.semi[cur as usize] {
                u
            } else {
                pw
            };
            cur = next;
        }
    }

    for w in 2..=k {
        if dom[w] != lt.semi[w] {
            dom[w] = dom[dom[w] as usize];
        }
    }
    dom[1] = 0;
    dom
}

fn build_dom_tree_csr(
    n: usize,
    vertex: &[NodeId],
    idom_dfn: &[u32],
) -> (Vec<Option<NodeId>>, Vec<u32>, Vec<NodeId>) {
    let mut idom = vec![None; n];
    let mut dom_offsets = vec![0u32; n + 1];
    for w in 2..vertex.len() {
        let b = vertex[w];
        let p_dfn = idom_dfn[w];
        if p_dfn != 0 {
            let parent = vertex[p_dfn as usize];
            idom[b.index()] = Some(parent);
            dom_offsets[parent.index() + 1] = dom_offsets[parent.index() + 1].saturating_add(1);
        }
    }
    for i in 1..=n {
        dom_offsets[i] = dom_offsets[i].saturating_add(dom_offsets[i - 1]);
    }
    let mut dom_children = vec![NodeId(0); dom_offsets[n] as usize];
    let mut cursor = dom_offsets[..n].to_vec();
    for &b in vertex.iter().skip(2) {
        if let Some(parent) = idom[b.index()] {
            let slot = cursor[parent.index()] as usize;
            cursor[parent.index()] += 1;
            dom_children[slot] = b;
        }
    }
    (idom, dom_offsets, dom_children)
}

fn compute_euler_tour(
    n: usize,
    entry: NodeId,
    offsets: &[u32],
    children: &[NodeId],
) -> (Vec<u32>, Vec<u32>) {
    let mut tin = vec![0u32; n];
    let mut tout = vec![0u32; n];
    let mut timer = 0u32;
    let mut stack: Vec<(u32, usize)> = Vec::with_capacity(n.min(64));
    stack.push((entry.0, offsets[entry.index()] as usize));
    timer += 1;
    tin[entry.index()] = timer;

    while let Some((u, cursor)) = stack.last_mut() {
        let u_idx = *u as usize;
        let end = offsets[u_idx + 1] as usize;
        if *cursor < end {
            let child = children[*cursor];
            *cursor += 1;
            timer += 1;
            tin[child.index()] = timer;
            stack.push((child.0, offsets[child.index()] as usize));
        } else {
            tout[u_idx] = timer;
            stack.pop();
        }
    }

    (tin, tout)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lt_balance_helpers_handle_u32_high_bit_without_overflow() {
        let half = 1u32 << 31;
        assert!(lt_should_swap_child(half, half));
        assert!(!lt_should_swap_child(u32::MAX, 1u32 << 30));
        assert!(lt_should_flatten(half, half, half));
        assert!(!lt_should_flatten(half - 1, half, half));
        let g = DiGraph::from_edges(2, &[(NodeId(0), NodeId(1))]);
        assert!(matches!(
            Dominators::compute(&g, NodeId(0)),
            Ok(dom) if dom.dom_children(NodeId(u32::MAX)).is_empty()
        ));
    }
}
