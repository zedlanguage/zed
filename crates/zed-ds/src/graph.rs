//! Flat Compressed Sparse Row (CSR) directed graph and deterministic Kahn topological sort.
//!
//! Complexity:
//! - [`DiGraphBuilder::build`]: `O(V + E)` time with exactly 2 flat `Vec` allocations
//!   (`offsets` and `targets`), avoiding per-vertex `Vec<Vec<_>>` pointer chasing.
//! - [`DiGraph::successors`]: `O(1)` contiguous slice lookup in deterministic order.
//! - [`DiGraph::reverse`]: `O(V + E)` CSR transpose.
//! - [`topo_sort`]: Kahn's algorithm with deterministic min-heap tie-breaking
//!   (`O((V + E) log V)`) and `O(V + E)` iterative elementary cycle extraction on failure.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::{DsError, NodeId};

/// Maximum addressable vertex count in a CSR [`DiGraph`] (`u32::MAX - 1`,
/// giving valid vertex IDs `0..u32::MAX - 1` so `offsets.len() == node_count + 1`
/// and 1-based DFS numbering fit in `u32` with `u32::MAX` reserved as sentinel).
const MAX_DIGRAPH_NODES: usize = (u32::MAX - 1) as usize;

/// Builder producing an immutable flat CSR [`DiGraph`].
#[derive(Clone, Debug, Default)]
pub struct DiGraphBuilder {
    node_count: usize,
    edges: Vec<(NodeId, NodeId)>,
}

impl DiGraphBuilder {
    /// Creates an empty builder with `0` nodes and `0` edges.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            node_count: 0,
            edges: Vec::new(),
        }
    }

    /// Creates a builder pre-sized with `node_count` vertices `0..node_count`
    /// (clamped to `MAX_DIGRAPH_NODES` for consistency with [`Self::build`]).
    #[must_use]
    pub fn with_nodes(node_count: usize) -> Self {
        Self {
            node_count: node_count.min(MAX_DIGRAPH_NODES),
            edges: Vec::new(),
        }
    }

    /// Pre-allocates storage for `edge_cap` edges.
    #[must_use]
    pub fn with_edge_capacity(mut self, edge_cap: usize) -> Self {
        self.edges.reserve(edge_cap);
        self
    }

    /// Adds a fresh vertex and returns its [`NodeId`], enforcing the
    /// `u32::MAX - 1` vertex limit consistent with [`Self::build`].
    pub fn add_node(&mut self) -> Result<NodeId, DsError> {
        let raw = checked_digraph_add_node(self.node_count)?;
        self.node_count += 1;
        Ok(NodeId(raw))
    }

    /// Appends a directed edge `from -> to`, growing `node_count` if needed.
    ///
    /// Ignores edges referencing endpoints at or above `u32::MAX - 1` (which
    /// would exceed [`DiGraph`]'s `u32::MAX - 1` vertex limit); prefer
    /// [`Self::try_add_edge`] for strict bounds validation.
    pub fn add_edge(&mut self, from: NodeId, to: NodeId) {
        let Some(need) = from.index().max(to.index()).checked_add(1) else {
            return;
        };
        if need > MAX_DIGRAPH_NODES {
            return;
        }
        if need > self.node_count {
            self.node_count = need;
        }
        self.edges.push((from, to));
    }

    /// Appends a directed edge `from -> to` after validating both endpoints lie in `0..node_count`.
    pub fn try_add_edge(&mut self, from: NodeId, to: NodeId) -> Result<(), DsError> {
        if from.index() >= self.node_count {
            return Err(DsError::NodeOutOfBounds {
                node: from,
                node_count: self.node_count,
            });
        }
        if to.index() >= self.node_count {
            return Err(DsError::NodeOutOfBounds {
                node: to,
                node_count: self.node_count,
            });
        }
        self.edges.push((from, to));
        Ok(())
    }

    /// Finalizes the graph into flat CSR representation in `O(V + E)`.
    #[must_use]
    pub fn build(self) -> DiGraph {
        DiGraph::from_edges(self.node_count, &self.edges)
    }
}

/// Immutable directed graph stored in flat Compressed Sparse Row (CSR) layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiGraph {
    /// Length `node_count + 1`; vertex `u`'s successors occupy
    /// `targets[offsets[u]..offsets[u + 1]]`.
    offsets: Vec<u32>,
    targets: Vec<NodeId>,
}

impl Default for DiGraph {
    fn default() -> Self {
        Self {
            offsets: vec![0],
            targets: Vec::new(),
        }
    }
}

impl DiGraph {
    /// Constructs a CSR graph from `node_count` and an edge slice in `O(V + E)`,
    /// validating that `node_count < u32::MAX`, total edges fit in `u32`, and
    /// every endpoint lies in `0..node_count`.
    pub fn try_from_edges(node_count: usize, edges: &[(NodeId, NodeId)]) -> Result<Self, DsError> {
        checked_digraph_capacity(node_count, edges.len())?;
        let mut offsets = vec![0u32; node_count + 1];
        for &(from, to) in edges {
            if from.index() >= node_count {
                return Err(DsError::NodeOutOfBounds {
                    node: from,
                    node_count,
                });
            }
            if to.index() >= node_count {
                return Err(DsError::NodeOutOfBounds {
                    node: to,
                    node_count,
                });
            }
            offsets[from.index() + 1] = offsets[from.index() + 1].saturating_add(1);
        }
        for i in 1..=node_count {
            offsets[i] = offsets[i].saturating_add(offsets[i - 1]);
        }
        let edge_len = offsets[node_count] as usize;
        let mut targets = vec![NodeId(0); edge_len];
        let mut cursor = offsets[..node_count].to_vec();
        for &(from, to) in edges {
            let slot = cursor[from.index()] as usize;
            cursor[from.index()] += 1;
            targets[slot] = to;
        }
        Ok(Self { offsets, targets })
    }

    /// Constructs a CSR graph from `node_count` and an edge slice in `O(V + E)`,
    /// ignoring any edges with out-of-range endpoints.
    ///
    /// Prefer [`Self::try_from_edges`] when out-of-bounds edges must be rejected.
    #[must_use]
    pub fn from_edges(node_count: usize, edges: &[(NodeId, NodeId)]) -> Self {
        Self::from_edges_with_cap(node_count, edges, u32::MAX)
    }

    pub(crate) fn from_edges_with_cap(
        node_count: usize,
        edges: &[(NodeId, NodeId)],
        max_edges: u32,
    ) -> Self {
        let safe_nodes = node_count.min(MAX_DIGRAPH_NODES);
        let mut offsets = vec![0u32; safe_nodes + 1];
        let mut accepted = 0u32;
        for &(from, to) in edges {
            if from.index() < safe_nodes && to.index() < safe_nodes {
                if accepted == max_edges {
                    break;
                }
                accepted += 1;
                offsets[from.index() + 1] += 1;
            }
        }
        for i in 1..=safe_nodes {
            offsets[i] += offsets[i - 1];
        }
        let mut targets = vec![NodeId(0); accepted as usize];
        let mut cursor = offsets[..safe_nodes].to_vec();
        let mut written = 0u32;
        for &(from, to) in edges {
            if from.index() < safe_nodes && to.index() < safe_nodes {
                if written == accepted {
                    break;
                }
                let slot = cursor[from.index()] as usize;
                cursor[from.index()] += 1;
                targets[slot] = to;
                written += 1;
            }
        }
        Self { offsets, targets }
    }

    /// Returns the number of vertices `V`.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    /// Returns the number of directed edges `E`.
    #[must_use]
    pub fn edge_count(&self) -> usize {
        self.targets.len()
    }

    /// Iterates over all vertices `NodeId(0)..NodeId(V)` in ascending order.
    pub fn nodes(&self) -> impl DoubleEndedIterator<Item = NodeId> + ExactSizeIterator {
        (0..self.node_count()).map(|i| NodeId(u32::try_from(i).unwrap_or(u32::MAX)))
    }

    /// Returns the contiguous slice of outgoing neighbors of `u` in `O(1)`.
    #[must_use]
    pub fn successors(&self, u: NodeId) -> &[NodeId] {
        let idx = u.index();
        if idx >= self.node_count() {
            return &[];
        }
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        &self.targets[start..end]
    }

    /// Returns the out-degree of `u` in `O(1)`.
    #[must_use]
    pub fn out_degree(&self, u: NodeId) -> usize {
        self.successors(u).len()
    }

    /// Returns the transpose graph with every edge `u -> v` reversed to `v -> u` in `O(V + E)`.
    #[must_use]
    pub fn reverse(&self) -> Self {
        let n = self.node_count();
        let mut offsets = vec![0u32; n + 1];
        for &to in &self.targets {
            offsets[to.index() + 1] = offsets[to.index() + 1].saturating_add(1);
        }
        for i in 1..=n {
            offsets[i] = offsets[i].saturating_add(offsets[i - 1]);
        }
        let mut targets = vec![NodeId(0); self.targets.len()];
        let mut cursor = offsets[..n].to_vec();
        for u in self.nodes() {
            for &to in self.successors(u) {
                let slot = cursor[to.index()] as usize;
                cursor[to.index()] += 1;
                targets[slot] = u;
            }
        }
        Self { offsets, targets }
    }
}

/// Computes a deterministic topological order of `g` using Kahn's algorithm with
/// ascending-[`NodeId`] tie-breaking.
///
/// Returns `Ok(order)` when `g` is acyclic (`order.len() == g.node_count()`), or
/// `Err(cycle)` containing a concrete directed elementary cycle `[v0, ..., vk, v0]`
/// witnessing non-acyclicity.
pub fn topo_sort(g: &DiGraph) -> Result<Vec<NodeId>, Vec<NodeId>> {
    let n = g.node_count();
    let mut indeg = vec![0u32; n];
    for u in g.nodes() {
        for &v in g.successors(u) {
            indeg[v.index()] = indeg[v.index()].saturating_add(1);
        }
    }

    let mut ready: BinaryHeap<Reverse<NodeId>> = BinaryHeap::new();
    for (idx, &deg) in indeg.iter().enumerate() {
        if deg == 0 {
            ready.push(Reverse(NodeId(u32::try_from(idx).unwrap_or(u32::MAX))));
        }
    }

    let mut order = Vec::with_capacity(n);
    while let Some(Reverse(u)) = ready.pop() {
        order.push(u);
        for &v in g.successors(u) {
            let d = &mut indeg[v.index()];
            *d = d.saturating_sub(1);
            if *d == 0 {
                ready.push(Reverse(v));
            }
        }
    }

    if order.len() == n {
        Ok(order)
    } else {
        Err(extract_cycle_witness(g, &indeg))
    }
}

/// Extracts an elementary directed cycle `[v0, ..., vk, v0]` from the residual
/// subgraph `{ u : indeg[u] > 0 }` in `O(V + E)` without recursion.
fn extract_cycle_witness(g: &DiGraph, indeg: &[u32]) -> Vec<NodeId> {
    let n = g.node_count();
    let mut pred = vec![u32::MAX; n];
    for u in g.nodes() {
        if indeg[u.index()] == 0 {
            continue;
        }
        for &v in g.successors(u) {
            if indeg[v.index()] > 0 && pred[v.index()] == u32::MAX {
                pred[v.index()] = u.0;
            }
        }
    }

    let Some(start) = indeg.iter().position(|&d| d > 0) else {
        return Vec::new();
    };
    let mut seen_at = vec![u32::MAX; n];
    let mut trail: Vec<NodeId> = Vec::new();
    let mut cur = start;
    while seen_at[cur] == u32::MAX {
        seen_at[cur] = u32::try_from(trail.len()).unwrap_or(u32::MAX);
        trail.push(NodeId(u32::try_from(cur).unwrap_or(u32::MAX)));
        let p = pred[cur];
        if p == u32::MAX {
            break;
        }
        cur = p as usize;
    }

    let repeat_pos = seen_at[cur] as usize;
    let mut cycle: Vec<NodeId> = trail.get(repeat_pos..).unwrap_or(&[]).to_vec();
    cycle.reverse();
    if let Some(&first) = cycle.first() {
        cycle.push(first);
    }
    cycle
}

fn checked_digraph_add_node(node_count: usize) -> Result<u32, DsError> {
    if node_count >= MAX_DIGRAPH_NODES {
        return Err(DsError::CapacityOverflow { what: "digraph" });
    }
    u32::try_from(node_count).map_err(|_| DsError::CapacityOverflow { what: "digraph" })
}

fn checked_digraph_capacity(node_count: usize, edge_count: usize) -> Result<(), DsError> {
    if node_count > MAX_DIGRAPH_NODES
        || node_count.checked_add(1).is_none()
        || u32::try_from(edge_count).is_err()
    {
        return Err(DsError::CapacityOverflow { what: "digraph" });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digraph_capacity_checks_reject_sentinel_and_overflow() {
        assert_eq!(checked_digraph_capacity(0, 0), Ok(()));
        assert_eq!(
            checked_digraph_capacity((u32::MAX - 1) as usize, u32::MAX as usize),
            Ok(())
        );
        assert_eq!(
            checked_digraph_capacity(u32::MAX as usize, 0),
            Err(DsError::CapacityOverflow { what: "digraph" })
        );
        assert_eq!(
            checked_digraph_add_node((u32::MAX - 2) as usize),
            Ok(u32::MAX - 2)
        );
        assert_eq!(
            checked_digraph_add_node((u32::MAX - 1) as usize),
            Err(DsError::CapacityOverflow { what: "digraph" })
        );
        assert_eq!(
            DiGraph::try_from_edges(usize::MAX, &[]),
            Err(DsError::CapacityOverflow { what: "digraph" })
        );
        let mut b = DiGraphBuilder::new();
        b.add_edge(NodeId(0), NodeId(u32::MAX));
        b.add_edge(NodeId(0), NodeId(u32::MAX - 1));
        b.add_edge(NodeId(u32::MAX - 1), NodeId(0));
        assert_eq!(b.build().node_count(), 0);
    }

    #[test]
    fn with_nodes_clamps_and_from_edges_respects_edge_cap() {
        let mut b = DiGraphBuilder::with_nodes(usize::MAX);
        assert_eq!(
            b.try_add_edge(NodeId(0), NodeId(u32::MAX - 1)),
            Err(DsError::NodeOutOfBounds {
                node: NodeId(u32::MAX - 1),
                node_count: MAX_DIGRAPH_NODES,
            })
        );
        assert_eq!(
            b.try_add_edge(NodeId(0), NodeId(u32::MAX)),
            Err(DsError::NodeOutOfBounds {
                node: NodeId(u32::MAX),
                node_count: MAX_DIGRAPH_NODES,
            })
        );

        let edges = [
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(0)),
            (NodeId(0), NodeId(0)),
            (NodeId(1), NodeId(1)),
        ];
        let g = DiGraph::from_edges_with_cap(2, &edges, 2);
        assert_eq!(g.node_count(), 2);
        assert_eq!(g.edge_count(), 2);
        assert_eq!(g.successors(NodeId(0)), &[NodeId(1)]);
        assert_eq!(g.successors(NodeId(1)), &[NodeId(0)]);
    }
}
