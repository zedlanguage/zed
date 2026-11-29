//! Shared Layer-0 data structures and iterative graph algorithms for Zed.
//!
//! Zero external runtime dependencies, `unsafe_code = "forbid"`, deterministic
//! iteration everywhere, and explicit iterative stacks so deep graphs never
//! overflow the native call stack.

mod arena;
mod bitset;
mod dom;
mod graph;
mod id;
mod radix;
mod scc;
mod union_find;
mod wto;

use std::fmt;

pub use arena::{Arena, DenseMap};
pub use bitset::{BitSet, BitSetOnes};
pub use dom::Dominators;
pub use graph::{DiGraph, DiGraphBuilder, topo_sort};
pub use id::{Id, NodeId};
pub use radix::{radix_sort_by_u32, radix_sort_by_u64};
pub use scc::{SccResult, tarjan_scc};
pub use union_find::UnionFind;
pub use wto::{WtoElem, bourdoncle_wto, bourdoncle_wto_all};

/// Typed errors returned by `zed-ds` capacity and bounds checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DsError {
    /// An arena or union-find table reached the `u32::MAX` handle capacity.
    CapacityOverflow {
        /// Human-readable structure name.
        what: &'static str,
    },
    /// A node identifier exceeds the graph's node count.
    NodeOutOfBounds {
        /// Invalid node identifier.
        node: NodeId,
        /// Valid node count (`0..node_count`).
        node_count: usize,
    },
}

impl fmt::Display for DsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CapacityOverflow { what } => {
                write!(f, "{what} exceeded maximum u32 handle capacity")
            }
            Self::NodeOutOfBounds { node, node_count } => {
                write!(
                    f,
                    "node {} is out of bounds for graph with {node_count} nodes",
                    node.0
                )
            }
        }
    }
}

impl std::error::Error for DsError {}
