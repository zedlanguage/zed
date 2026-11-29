//! Iterative Cooper-Harvey-Kennedy dominator tree and dominance frontiers.
//!
//! Reference: K. D. Cooper, T. J. Harvey, and K. Kennedy, "A simple, fast
//! dominance algorithm", Software: Practice and Experience / Rice CS
//! TR-06-33870, 2001 (checked 2026-11-29): Figures 3 and 5.
//!
//! Complexity: near-linear `O(V + E)` in practice on structured CFGs; `O(1)`
//! `dominates(a, b)` queries via iterative Euler tour `(tin, tout)` timestamps
//! on the dominator tree (avoiding `O(depth)` ancestor walks).

use crate::{DiGraph, DsError, NodeId};

const UNREACHABLE: u32 = u32::MAX;

/// Precomputed dominator tree for vertices reachable from `entry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dominators {
    entry: NodeId,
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
    /// Computes the dominator tree of `g` rooted at `entry` without recursion.
    pub fn compute(g: &DiGraph, entry: NodeId) -> Result<Self, DsError> {
        let n = g.node_count();
        if entry.index() >= n {
            return Err(DsError::NodeOutOfBounds {
                node: entry,
                node_count: n,
            });
        }

        // Step 1: iterative DFS postorder -> reverse postorder (`rpo[0] == entry`).
        let rpo = compute_rpo(g, entry);
        let mut rpo_of = vec![UNREACHABLE; n];
        let mut reachable = vec![false; n];
        for (pos, &node) in rpo.iter().enumerate() {
            rpo_of[node.index()] = u32::try_from(pos).unwrap_or(u32::MAX);
            reachable[node.index()] = true;
        }

        // Step 2: predecessors via CSR transpose (`O(V + E)`).
        let preds = g.reverse();

        // Step 3: Cooper-Harvey-Kennedy iterative fixed point in RPO space.
        let idom_rpo = solve_idom_rpo(&rpo, &rpo_of, &preds);

        // Step 4: map immediate dominators to CSR dom tree and run Euler tour for O(1) queries.
        let (idom, dom_offsets, dom_children) = build_dom_tree_csr(n, &rpo, &idom_rpo);
        let (tin, tout) = compute_euler_tour(n, entry, &dom_offsets, &dom_children);

        Ok(Self {
            entry,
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
    pub fn is_reachable(&self, u: NodeId) -> bool {
        self.reachable.get(u.index()).copied().unwrap_or(false)
    }

    /// Returns the immediate dominator of `u`, or `None` for `entry` and unreachable nodes.
    #[must_use]
    pub fn idom(&self, u: NodeId) -> Option<NodeId> {
        self.idom.get(u.index()).copied().flatten()
    }

    /// Returns `true` iff `a` dominates `b` (`a dom b`), in `O(1)`.
    #[must_use]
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
        if idx + 1 >= self.dom_offsets.len() {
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
    /// Cooper-Harvey-Kennedy Figure 5, returning sorted deduplicated frontier lists.
    #[must_use]
    pub fn dom_frontiers(&self, g: &DiGraph) -> Vec<Vec<NodeId>> {
        let n = g.node_count();
        let preds = g.reverse();
        let mut frontiers = vec![Vec::new(); n];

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
                    if Some(r) == stop {
                        break;
                    }
                    frontiers[r.index()].push(b);
                    runner = self.idom(r);
                }
            }
        }

        for df in &mut frontiers {
            df.sort_unstable();
            df.dedup();
        }
        frontiers
    }
}

fn solve_idom_rpo(rpo: &[NodeId], rpo_of: &[u32], preds: &DiGraph) -> Vec<u32> {
    let r_len = rpo.len();
    let mut idom_rpo = vec![UNREACHABLE; r_len];
    idom_rpo[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        for b_rpo in 1..r_len {
            let b_node = rpo[b_rpo];
            let mut new_idom = UNREACHABLE;
            for &p in preds.successors(b_node) {
                let p_rpo = rpo_of[p.index()];
                if p_rpo == UNREACHABLE || idom_rpo[p_rpo as usize] == UNREACHABLE {
                    continue;
                }
                new_idom = if new_idom == UNREACHABLE {
                    p_rpo
                } else {
                    intersect_rpo(&idom_rpo, p_rpo, new_idom)
                };
            }
            if new_idom != UNREACHABLE && idom_rpo[b_rpo] != new_idom {
                idom_rpo[b_rpo] = new_idom;
                changed = true;
            }
        }
    }
    idom_rpo
}

fn build_dom_tree_csr(
    n: usize,
    rpo: &[NodeId],
    idom_rpo: &[u32],
) -> (Vec<Option<NodeId>>, Vec<u32>, Vec<NodeId>) {
    let mut idom = vec![None; n];
    let mut dom_offsets = vec![0u32; n + 1];
    for b_rpo in 1..rpo.len() {
        let b = rpo[b_rpo];
        let p_rpo = idom_rpo[b_rpo];
        if p_rpo != UNREACHABLE {
            let parent = rpo[p_rpo as usize];
            idom[b.index()] = Some(parent);
            dom_offsets[parent.index() + 1] = dom_offsets[parent.index() + 1].saturating_add(1);
        }
    }
    for i in 1..=n {
        dom_offsets[i] = dom_offsets[i].saturating_add(dom_offsets[i - 1]);
    }
    let mut dom_children = vec![NodeId(0); dom_offsets[n] as usize];
    let mut cursor = dom_offsets[..n].to_vec();
    for &b in rpo.iter().skip(1) {
        if let Some(parent) = idom[b.index()] {
            let slot = cursor[parent.index()] as usize;
            cursor[parent.index()] += 1;
            dom_children[slot] = b;
        }
    }
    (idom, dom_offsets, dom_children)
}

fn compute_rpo(g: &DiGraph, entry: NodeId) -> Vec<NodeId> {
    let n = g.node_count();
    let mut visited = vec![false; n];
    let mut postorder = Vec::new();
    let mut stack: Vec<(NodeId, usize)> = vec![(entry, 0)];
    visited[entry.index()] = true;

    while let Some((u, edge_idx)) = stack.last_mut() {
        let u_val = *u;
        let succs = g.successors(u_val);
        if *edge_idx < succs.len() {
            let v = succs[*edge_idx];
            *edge_idx += 1;
            if !visited[v.index()] {
                visited[v.index()] = true;
                stack.push((v, 0));
            }
        } else {
            postorder.push(u_val);
            stack.pop();
        }
    }

    postorder.reverse();
    postorder
}

#[inline]
fn intersect_rpo(idom_rpo: &[u32], mut f1: u32, mut f2: u32) -> u32 {
    while f1 != f2 {
        while f1 > f2 {
            f1 = idom_rpo[f1 as usize];
        }
        while f2 > f1 {
            f2 = idom_rpo[f2 as usize];
        }
    }
    f1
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
    let mut stack: Vec<(u32, usize)> = vec![(entry.0, offsets[entry.index()] as usize)];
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
