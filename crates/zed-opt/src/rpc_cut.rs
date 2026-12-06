//! Strictly iterative authority-constrained min-cut auto-RPC keypath cut solver
//! (`R7-02b/place-solver`, `design/05-04 §4.6`, `design/05-05 §6.3`, Corpus `#30`).
//!
//! Partitions a program's dataflow/keypath dependency graph across Client and Server
//! authority domains via exact iterative Dinic `s-t` min-cut while fail-closed
//! forbidding `#secret` values, linear capability handles, and non-grammar-serializable
//! edges from crossing the RPC boundary, and emits a canonical BLAKE3 boundary schema
//! handshake digest (`#contractMismatch` protection).

#![forbid(unsafe_code)]

mod model;
mod solver;
mod zir_bridge;

pub use model::{
    AuthorityPin, CutDirection, CutEdge, MAX_RPC_EDGES, MAX_WIRE_COST, RPC_CUT_PLAN_DOMAIN,
    RPC_HANDSHAKE_DOMAIN, RpcCutError, RpcCutPlan, RpcEdge, RpcGraph, RpcNode, RpcNodeId, RpcSide,
    hash_cut_plan, hash_handshake,
};
pub use solver::{check_contract_handshake, solve_rpc_cut, verify_rpc_cut};
pub use zir_bridge::build_rpc_graph_from_zir;
