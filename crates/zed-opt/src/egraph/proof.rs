//! Flat spanning-forest proof edge log for downstream `R7-02a/egraph-cert`
//! merge-explanation certificate extraction (`R7-02a/egraph-core`).
//!
//! Every non-trivial union (explicit rewrite or congruence closure) appends one
//! [`ProofEdge`] and two intrusive half-edges in strictly `O(1)` amortized time.
//! Because edges are only added between distinct equivalence classes, the graph
//! is a spanning forest whose connected components equal the e-classes; every
//! intra-class node pair has a unique simple explanation path extracted
//! strictly iteratively via BFS with zero recursion.

#![forbid(unsafe_code)]

use std::fmt;

use zed_ds::Id;
use zed_hash::FastHashMap;

use super::analysis::MergeReason;
use super::node::{EClassId, ENodeId};

const NO_HALF_EDGE: u32 = u32::MAX;

/// Compact `Copy` handle to a recorded [`ProofEdge`] in the e-graph proof forest.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofEdgeId(pub u32);

impl Id for ProofEdgeId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for ProofEdgeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "p{}", self.0)
    }
}

/// One undirected merge justification edge connecting two witness e-nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProofEdge {
    /// Dense index of this proof edge.
    pub id: ProofEdgeId,
    /// Left-hand witness e-node in `lhs_class` at the time of merge.
    pub lhs: ENodeId,
    /// Right-hand witness e-node in `rhs_class` at the time of merge.
    pub rhs: ENodeId,
    /// Left-hand canonical e-class immediately prior to merge.
    pub lhs_class: EClassId,
    /// Right-hand canonical e-class immediately prior to merge.
    pub rhs_class: EClassId,
    /// Justification reason (explicit rule, congruence, AC canonicalization, or fold).
    pub reason: MergeReason,
}

/// One oriented step along a proof-forest equivalence path from `src` to `dst`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProofStep {
    /// Underlying merge edge traversed by this step.
    pub edge_id: ProofEdgeId,
    /// `true` when traversing `edge.lhs -> edge.rhs`; `false` for `edge.rhs -> edge.lhs`.
    pub forward: bool,
}

#[derive(Clone, Copy, Debug)]
struct HalfEdge {
    to: ENodeId,
    edge_id: ProofEdgeId,
    forward: bool,
    next: u32,
}

/// Flat intrusive-adjacency spanning forest recording every e-graph merge edge.
#[derive(Clone, Debug, Default)]
pub(crate) struct ProofForest {
    adj_head: Vec<u32>,
    half_edges: Vec<HalfEdge>,
    edges: Vec<ProofEdge>,
}

impl ProofForest {
    /// Creates an empty proof forest with pre-reserved node and edge capacities.
    pub(crate) fn with_capacity(nodes: usize) -> Self {
        Self {
            adj_head: Vec::with_capacity(nodes),
            half_edges: Vec::with_capacity(nodes.saturating_mul(2)),
            edges: Vec::with_capacity(nodes),
        }
    }

    /// Registers a newly interned [`ENodeId`] as an isolated singleton vertex.
    pub(crate) fn add_node(&mut self) {
        self.adj_head.push(NO_HALF_EDGE);
    }

    /// Records one undirected merge edge linking `lhs` and `rhs` in `O(1)` time.
    pub(crate) fn record_merge(
        &mut self,
        lhs: ENodeId,
        rhs: ENodeId,
        lhs_class: EClassId,
        rhs_class: EClassId,
        reason: MergeReason,
    ) -> ProofEdgeId {
        let id = ProofEdgeId(u32::try_from(self.edges.len()).unwrap_or(u32::MAX));
        self.edges.push(ProofEdge {
            id,
            lhs,
            rhs,
            lhs_class,
            rhs_class,
            reason,
        });
        self.push_half_edge(lhs, rhs, id, true);
        self.push_half_edge(rhs, lhs, id, false);
        id
    }

    fn push_half_edge(&mut self, from: ENodeId, to: ENodeId, edge_id: ProofEdgeId, forward: bool) {
        let idx = u32::try_from(self.half_edges.len()).unwrap_or(u32::MAX);
        let head = self.adj_head[from.0 as usize];
        self.half_edges.push(HalfEdge {
            to,
            edge_id,
            forward,
            next: head,
        });
        self.adj_head[from.0 as usize] = idx;
    }

    /// Returns all recorded merge edges in chronological insertion order.
    #[must_use]
    pub(crate) fn edges(&self) -> &[ProofEdge] {
        &self.edges
    }

    /// Returns the merge edge with identifier `id`, if present.
    #[must_use]
    pub(crate) fn edge(&self, id: ProofEdgeId) -> Option<&ProofEdge> {
        self.edges.get(id.0 as usize)
    }

    /// Extracts the unique simple path of oriented [`ProofStep`]s from `src` to
    /// `dst` strictly iteratively via BFS over `src`'s connected component.
    #[must_use]
    pub(crate) fn explain_path(&self, src: ENodeId, dst: ENodeId) -> Option<Vec<ProofStep>> {
        if src == dst {
            return Some(Vec::new());
        }
        let mut queue = Vec::new();
        let mut head = 0usize;
        let mut parent: FastHashMap<ENodeId, (ENodeId, ProofStep)> = FastHashMap::default();
        queue.push(src);
        let mut found = false;

        while head < queue.len() {
            let cur = queue[head];
            head += 1;
            let mut edge_idx = self.adj_head[cur.0 as usize];
            while edge_idx != NO_HALF_EDGE {
                let he = self.half_edges[edge_idx as usize];
                edge_idx = he.next;
                if he.to == src || parent.contains_key(&he.to) {
                    continue;
                }
                let step = ProofStep {
                    edge_id: he.edge_id,
                    forward: he.forward,
                };
                parent.insert(he.to, (cur, step));
                if he.to == dst {
                    found = true;
                    break;
                }
                queue.push(he.to);
            }
            if found {
                break;
            }
        }

        if !found {
            return None;
        }
        let mut path = Vec::new();
        let mut cur = dst;
        while cur != src
            && let Some(&(prev, step)) = parent.get(&cur)
        {
            path.push(step);
            cur = prev;
        }
        path.reverse();
        Some(path)
    }
}
