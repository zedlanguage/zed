//! Data model, errors, ZIR bridge, and canonical BLAKE3 digests for the
//! authority-constrained auto-RPC keypath cut solver.

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_hash::Hasher;
use zed_zir::ValueId;

/// Canonical BLAKE3 domain tag for [`RpcCutPlan::handshake_digest`] (`#contractMismatch`).
pub const RPC_HANDSHAKE_DOMAIN: &str = "zed.opt.rpc_contract_handshake.v1";

/// Canonical BLAKE3 domain tag for [`RpcCutPlan::plan_digest`].
pub const RPC_CUT_PLAN_DOMAIN: &str = "zed.opt.rpc_cut_plan.v1";

/// Maximum finite per-edge wire cost (`1 GiB`), keeping all finite cut sums strictly
/// below the internal uncuttable-constraint sentinel `INF_CAP`.
pub const MAX_WIRE_COST: u64 = 1u64 << 30;

/// Maximum graph edge count accepted by the solver to bound finite cut sums cleanly.
pub const MAX_RPC_EDGES: usize = 1_000_000;

/// Compact 4-byte `Copy` handle identifying one node in an [`RpcGraph`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RpcNodeId(pub u32);

impl fmt::Display for RpcNodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "rpc{}", self.0)
    }
}

/// Authority constraint pinning a node to Client, Server, or Flexible placement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AuthorityPin {
    /// Must execute on the Client side (e.g. `m.stdin`, `m.stdout`, local UI ports).
    ClientOnly,
    /// Must execute on the Server side (e.g. server price table, DB, server keys).
    ServerOnly,
    /// Pure computation eligible for either side to minimize RPC wire traffic.
    Flexible,
}

/// Partition side assigned to a node by the cut solver.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RpcSide {
    /// Placed in the Client partition (`S`).
    Client,
    /// Placed in the Server partition (`T`).
    Server,
}

impl RpcSide {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Client => 1,
            Self::Server => 2,
        }
    }
}

/// Direction of an edge crossing the synthesized RPC boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CutDirection {
    /// Request crossing from Client (`S`) to Server (`T`).
    ClientToServer,
    /// Response crossing from Server (`T`) back to Client (`S`).
    ServerToClient,
}

impl CutDirection {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::ClientToServer => 1,
            Self::ServerToClient => 2,
        }
    }
}

/// Single computation or state node in an [`RpcGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcNode {
    /// Dense zero-based node handle.
    pub id: RpcNodeId,
    /// Human-readable logical unit/node label.
    pub label: String,
    /// Authority pinning constraint.
    pub authority: AuthorityPin,
    /// `true` iff this node holds or computes `#secret` / `@cryptosafe` data.
    pub secret: bool,
    /// `true` iff this node holds a linear capability / port handle that cannot be serialized.
    pub capability_bearing: bool,
}

/// Directed dataflow / keypath edge between two nodes in an [`RpcGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcEdge {
    /// Producer node.
    pub src: RpcNodeId,
    /// Consumer node.
    pub dst: RpcNodeId,
    /// Logical keypath or message name (e.g. `"api.Request"`, `"api.Response"`).
    pub keypath: String,
    /// Canonical schema/grammar signature hashed into the handshake digest.
    pub schema_tag: String,
    /// Calibrated wire serialization cost (`1..=MAX_WIRE_COST`).
    pub wire_cost: u64,
    /// `true` iff this payload carries a bijective struct grammar / wire codec.
    pub grammar_serializable: bool,
    /// `true` iff this edge carries `#secret` / `@cryptosafe` data (forbids cutting).
    pub secret_payload: bool,
}

/// Flat-arena keypath dependency graph partitioned by [`super::solve_rpc_cut`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RpcGraph {
    /// Dense node list (`nodes[i].id == RpcNodeId(i)`).
    pub nodes: Vec<RpcNode>,
    /// Directed dependency edges between nodes.
    pub edges: Vec<RpcEdge>,
}

impl RpcGraph {
    /// Creates an empty [`RpcGraph`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    /// Appends a node and returns its dense [`RpcNodeId`].
    pub fn add_node(
        &mut self,
        label: impl Into<String>,
        authority: AuthorityPin,
        secret: bool,
        capability_bearing: bool,
    ) -> RpcNodeId {
        let id = RpcNodeId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(RpcNode {
            id,
            label: label.into(),
            authority,
            secret,
            capability_bearing,
        });
        id
    }

    /// Appends a directed edge to the graph.
    pub fn add_edge(&mut self, edge: RpcEdge) {
        self.edges.push(edge);
    }

    /// Validates structural bounds fail-closed before solving.
    pub fn validate(&self) -> Result<(), RpcCutError> {
        if self.edges.len() > MAX_RPC_EDGES {
            return Err(RpcCutError::TooManyEdges {
                count: self.edges.len(),
            });
        }
        let n = self.nodes.len();
        for (idx, node) in self.nodes.iter().enumerate() {
            if node.id.0 as usize != idx {
                return Err(RpcCutError::MalformedNodeIndex {
                    expected: idx,
                    actual: node.id,
                });
            }
        }
        for (edge_idx, e) in self.edges.iter().enumerate() {
            if (e.src.0 as usize) >= n || (e.dst.0 as usize) >= n {
                return Err(RpcCutError::InvalidEdgeEndpoint {
                    edge_index: edge_idx,
                    src: e.src,
                    dst: e.dst,
                });
            }
            if e.keypath.is_empty() {
                return Err(RpcCutError::EmptyKeypath {
                    edge_index: edge_idx,
                });
            }
            if !(1..=MAX_WIRE_COST).contains(&e.wire_cost) {
                return Err(RpcCutError::WireCostOverflow {
                    edge_index: edge_idx,
                    wire_cost: e.wire_cost,
                });
            }
        }
        Ok(())
    }
}

/// One edge crossing the synthesized Client/Server RPC boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutEdge {
    /// Original index inside [`RpcGraph::edges`].
    pub edge_index: usize,
    /// Producer node ID.
    pub src: RpcNodeId,
    /// Consumer node ID.
    pub dst: RpcNodeId,
    /// Message crossing direction (`ClientToServer` or `ServerToClient`).
    pub direction: CutDirection,
    /// Logical keypath label on the wire boundary.
    pub keypath: String,
    /// Canonical schema/grammar tag hashed into [`RpcCutPlan::handshake_digest`].
    pub schema_tag: String,
    /// Calibrated wire cost for this edge.
    pub wire_cost: u64,
}

/// Complete certified auto-RPC keypath cut plan with `#contractMismatch` handshake digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcCutPlan {
    /// Partition assignment indexed by `RpcNodeId::0`.
    pub sides: Vec<RpcSide>,
    /// Deterministically sorted edges crossing the RPC boundary.
    pub cut_edges: Vec<CutEdge>,
    /// Exact sum of `wire_cost` across all `cut_edges` (global minimum cut).
    pub total_wire_cost: u64,
    /// Count of nodes assigned to [`RpcSide::Client`].
    pub client_count: usize,
    /// Count of nodes assigned to [`RpcSide::Server`].
    pub server_count: usize,
    /// Content-addressed boundary schema digest exchanged on RPC connect (`#contractMismatch`).
    pub handshake_digest: [u8; 32],
    /// Canonical framed BLAKE3 digest over the full partition plan.
    pub plan_digest: [u8; 32],
}

/// Fail-closed errors returned by [`super::solve_rpc_cut`], [`super::verify_rpc_cut`],
/// and [`super::check_contract_handshake`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RpcCutError {
    /// Graph exceeded [`MAX_RPC_EDGES`].
    #[error("RPC graph edge count {count} exceeds limit")]
    TooManyEdges {
        /// Supplied edge count.
        count: usize,
    },
    /// Node vector slot did not match its [`RpcNode::id`].
    #[error("malformed RPC node id {actual} at index {expected}")]
    MalformedNodeIndex {
        /// Expected dense slot.
        expected: usize,
        /// Stored node identifier.
        actual: RpcNodeId,
    },
    /// Edge referenced an out-of-bounds node ID.
    #[error("RPC edge #{edge_index} references out-of-bounds endpoint ({src} -> {dst})")]
    InvalidEdgeEndpoint {
        /// Offending edge index.
        edge_index: usize,
        /// Source endpoint.
        src: RpcNodeId,
        /// Destination endpoint.
        dst: RpcNodeId,
    },
    /// Edge carried an empty logical keypath label.
    #[error("RPC edge #{edge_index} has an empty keypath")]
    EmptyKeypath {
        /// Offending edge index.
        edge_index: usize,
    },
    /// Edge wire cost outside the supported range.
    #[error("RPC edge #{edge_index} wire_cost {wire_cost} outside 1..=MAX_WIRE_COST")]
    WireCostOverflow {
        /// Offending edge index.
        edge_index: usize,
        /// Supplied wire cost.
        wire_cost: u64,
    },
    /// Same value/node pinned to both Client and Server authority domains.
    #[error("conflicting ClientOnly and ServerOnly authority pin on value {value}")]
    DirectAuthorityConflict {
        /// Conflicting ZIR value.
        value: ValueId,
    },
    /// No legal cut exists without leaking a `#secret` / `@cryptosafe` value across RPC.
    #[error("cannot partition RPC boundary without leaking secret across edge #{edge_index}")]
    SecretLeakAcrossBoundary {
        /// Witness uncuttable edge on the conflict path.
        edge_index: usize,
    },
    /// No legal cut exists without sending a linear capability handle across RPC.
    #[error("cannot partition RPC boundary without leaking capability across edge #{edge_index}")]
    CapabilityLeakAcrossBoundary {
        /// Witness uncuttable edge on the conflict path.
        edge_index: usize,
    },
    /// No legal cut exists without cutting a non-grammar-serializable edge.
    #[error("cannot partition RPC boundary across non-serializable edge #{edge_index}")]
    UncuttableGrammarBoundary {
        /// Witness non-serializable edge on the conflict path.
        edge_index: usize,
    },
    /// Boundary ABI/schema handshake digests diverged (`#contractMismatch`).
    #[error("RPC boundary contract mismatch (#contractMismatch)")]
    ContractMismatch {
        /// Client-side handshake digest.
        client: [u8; 32],
        /// Server-side handshake digest.
        server: [u8; 32],
    },
    /// Independent post-solve verification detected an invariant failure.
    #[error("RPC cut plan invariant violated: {0}")]
    PlanInvariantViolation(&'static str),
}

/// Computes the canonical framed BLAKE3 `#contractMismatch` handshake digest.
#[must_use]
pub fn hash_handshake(cut_edges: &[CutEdge]) -> [u8; 32] {
    let mut h = Hasher::with_domain(RPC_HANDSHAKE_DOMAIN);
    h.write_u64(cut_edges.len() as u64);
    for c in cut_edges {
        h.write_tag(c.direction.tag());
        h.write_str(&c.keypath);
        h.write_str(&c.schema_tag);
    }
    *h.finish().as_bytes()
}

/// Computes the canonical framed BLAKE3 digest over `plan`.
#[must_use]
pub fn hash_cut_plan(plan: &RpcCutPlan) -> [u8; 32] {
    let mut h = Hasher::with_domain(RPC_CUT_PLAN_DOMAIN);
    h.write_u64(plan.sides.len() as u64);
    for &s in &plan.sides {
        h.write_tag(s.tag());
    }
    h.write_u64(plan.total_wire_cost);
    h.write_bytes(&plan.handshake_digest);
    h.write_u64(plan.cut_edges.len() as u64);
    for c in &plan.cut_edges {
        h.write_u64(c.edge_index as u64);
        h.write_u32(c.src.0);
        h.write_u32(c.dst.0);
        h.write_tag(c.direction.tag());
        h.write_str(&c.keypath);
        h.write_str(&c.schema_tag);
        h.write_u64(c.wire_cost);
    }
    *h.finish().as_bytes()
}
