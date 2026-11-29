//! Partial evaluation (`mix`), two-stage binding-time analysis, and deterministic admission limits.
//!
//! Uses only the specification-defined staging limits (`W = 10^8` work units,
//! `M = 64 MiB` memory) with zero ad-hoc hidden cutoffs.

use thiserror::Error;
use zed_zir::{ZirGraph, ZirOp};

/// Default work limit `W = 10^8` steps for partial evaluation.
pub const DEFAULT_WORK_LIMIT: u64 = 100_000_000;

/// Default memory limit `M = 64 MiB` for partial evaluation.
pub const DEFAULT_MEM_LIMIT_BYTES: usize = 64 * 1024 * 1024;

/// Explicit resource bounds governing partial evaluation (`mix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StageLimits {
    /// Maximum abstract evaluation steps (`W`).
    pub work_limit: u64,
    /// Maximum specialized-graph bytes (`M`).
    pub mem_limit_bytes: usize,
}

impl Default for StageLimits {
    fn default() -> Self {
        Self {
            work_limit: DEFAULT_WORK_LIMIT,
            mem_limit_bytes: DEFAULT_MEM_LIMIT_BYTES,
        }
    }
}

/// Binding-time classification of a ZIR node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BindingTime {
    /// Known completely at compile time and eligible for folding.
    Static,
    /// Depends on runtime inputs and must remain residualized.
    Dynamic,
}

/// Errors produced during binding-time analysis or staging.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StageError {
    /// Graph failed structural validation before staging.
    #[error("invalid ZIR input to staging: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Partial evaluation exceeded the configured work bound `W`.
    #[error("partial evaluation exceeded work limit ({limit} steps)")]
    WorkLimitExceeded {
        /// Configured `W` limit.
        limit: u64,
    },
}

/// Classifies every node in region 0 as [`BindingTime::Static`] or [`BindingTime::Dynamic`]
/// in a single `O(V + E)` topological sweep.
pub fn classify_binding_times(
    graph: &ZirGraph,
    limits: StageLimits,
) -> Result<Vec<BindingTime>, StageError> {
    graph.validate()?;
    let Some(root) = graph.regions.first() else {
        return Ok(Vec::new());
    };
    let mut times = Vec::with_capacity(root.nodes.len());
    let mut steps = 0u64;
    for node in &root.nodes {
        steps = steps.saturating_add(1);
        if steps > limits.work_limit {
            return Err(StageError::WorkLimitExceeded {
                limit: limits.work_limit,
            });
        }
        let bt = match node.op {
            ZirOp::ConstI64(_) | ZirOp::ConstBool(_) => BindingTime::Static,
            ZirOp::AddI64 | ZirOp::SubI64 | ZirOp::MulI64 | ZirOp::MakeTuple | ZirOp::Select => {
                if node
                    .inputs
                    .iter()
                    .all(|&inp| times.get(inp.0 as usize) == Some(&BindingTime::Static))
                {
                    BindingTime::Static
                } else {
                    BindingTime::Dynamic
                }
            }
        };
        times.push(bt);
    }
    Ok(times)
}

#[cfg(test)]
mod tests {
    use zed_zir::{NodeId, ZirNode, ZirRegion};

    use super::*;

    #[test]
    fn classifies_static_constant_graph_and_respects_work_limit() {
        let graph = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(3),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(4),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::MulI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        };
        let bts = classify_binding_times(&graph, StageLimits::default()).unwrap();
        assert_eq!(bts, vec![BindingTime::Static; 3]);

        let tight = StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        };
        assert_eq!(
            classify_binding_times(&graph, tight),
            Err(StageError::WorkLimitExceeded { limit: 2 })
        );
    }
}
