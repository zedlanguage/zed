//! Cost-guided acyclic and DAG-sharing e-graph extraction (`R7-02a/cost-extract`,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md §3.2(3)`).
//!
//! Modules:
//! - [`model`]: [`CostModel`], [`DefaultCostModel`], [`ExtractConfig`],
//!   [`ExtractedId`], [`ExtractedNode`], [`ExtractedDag`], [`ExtractError`],
//!   canonical deterministic tie-breaking, and [`verify_extracted_dag_acyclic`].
//! - [`knuth`]: strictly iterative `O((V + E) log V)` Knuth–Dijkstra
//!   superior-function acyclic extraction ([`extract_acyclic`]) with
//!   `@cryptosafe` / `Wipe` preservation and strict IEEE carrier boundaries.
//! - [`dag`]: deterministic DAG-sharing-aware bottom-up refinement
//!   ([`extract_dag_aware`]) guaranteeing strict acyclicity and
//!   `total_dag_cost <= total_tree_cost`.

#![forbid(unsafe_code)]

/// DAG-sharing-aware bottom-up extraction refinement (`extract_dag_aware`).
pub mod dag;
/// Superior-function `O((V + E) log V)` Knuth–Dijkstra acyclic extraction (`extract_acyclic`).
pub mod knuth;
/// Cost models, extracted DAG arena, errors, canonical tie-breaking, and acyclicity checker.
pub mod model;

pub use dag::extract_dag_aware;
pub use knuth::extract_acyclic;
pub use model::{
    CostModel, DefaultCostModel, ExtractConfig, ExtractError, ExtractedDag, ExtractedId,
    ExtractedNode, verify_extracted_dag_acyclic,
};
