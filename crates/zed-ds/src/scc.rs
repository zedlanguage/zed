//! Iterative Tarjan Strongly Connected Components (SCC) in `O(V + E)`.
//!
//! Reference: R. E. Tarjan, "Depth-first search and linear graph algorithms",
//! SIAM Journal on Computing 1(2), 1972, pp. 146–160, doi:10.1137/0201010
//! (checked 2026-11-29). Uses an explicit heap DFS stack so chains of 50,000+
//! vertices never risk native stack overflow.

use crate::{DiGraph, NodeId};

/// Result of Tarjan's strongly connected components decomposition.
///
/// `components` are ordered in reverse topological order (sink SCCs first,
/// root SCCs last): whenever an edge `u -> v` crosses distinct components,
/// `component_of[v] < component_of[u]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SccResult {
    /// Strongly connected components in reverse topological order.
    pub components: Vec<Vec<NodeId>>,
    /// Dense map `component_of[u.index()] -> index in components`.
    pub component_of: Vec<u32>,
}

impl SccResult {
    /// Returns the component index owning `u`, or `None` if out of bounds.
    #[must_use]
    pub fn component_id(&self, u: NodeId) -> Option<usize> {
        self.component_of.get(u.index()).map(|&id| id as usize)
    }

    /// Returns `true` when `g` has no cycles (every SCC is a singleton without a self-loop).
    #[must_use]
    pub fn is_dag(&self, g: &DiGraph) -> bool {
        if self.components.len() != g.node_count() {
            return false;
        }
        for u in g.nodes() {
            if g.successors(u).contains(&u) {
                return false;
            }
        }
        true
    }
}

/// Computes strongly connected components of `g` iteratively in `O(V + E)`.
#[must_use]
pub fn tarjan_scc(g: &DiGraph) -> SccResult {
    let n = g.node_count();
    let mut index = vec![0u32; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<u32> = Vec::with_capacity(n);
    let mut dfs_stack: Vec<(u32, usize)> = Vec::new();

    let mut components: Vec<Vec<NodeId>> = Vec::new();
    let mut component_of = vec![0u32; n];
    let mut next_index = 0u32;

    for start in 0..n {
        if index[start] != 0 {
            continue;
        }
        let s = u32::try_from(start).unwrap_or(u32::MAX);
        next_index += 1;
        index[start] = next_index;
        lowlink[start] = next_index;
        on_stack[start] = true;
        tarjan_stack.push(s);
        dfs_stack.push((s, 0));

        while let Some((u, edge_idx)) = dfs_stack.last_mut() {
            let u_val = *u;
            let u_idx = u_val as usize;
            let succs = g.successors(NodeId(u_val));

            if *edge_idx < succs.len() {
                let w_val = succs[*edge_idx].0;
                let w_idx = w_val as usize;
                *edge_idx += 1;

                if index[w_idx] == 0 {
                    next_index += 1;
                    index[w_idx] = next_index;
                    lowlink[w_idx] = next_index;
                    on_stack[w_idx] = true;
                    tarjan_stack.push(w_val);
                    dfs_stack.push((w_val, 0));
                } else if on_stack[w_idx] {
                    lowlink[u_idx] = lowlink[u_idx].min(index[w_idx]);
                }
            } else {
                let finished_low = lowlink[u_idx];
                if finished_low == index[u_idx] {
                    let comp_id = u32::try_from(components.len()).unwrap_or(u32::MAX);
                    let mut comp = Vec::new();
                    while let Some(w_val) = tarjan_stack.pop() {
                        let w_idx = w_val as usize;
                        on_stack[w_idx] = false;
                        component_of[w_idx] = comp_id;
                        comp.push(NodeId(w_val));
                        if w_val == u_val {
                            break;
                        }
                    }
                    components.push(comp);
                }
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last() {
                    let p_idx = parent as usize;
                    lowlink[p_idx] = lowlink[p_idx].min(finished_low);
                }
            }
        }
    }

    SccResult {
        components,
        component_of,
    }
}
