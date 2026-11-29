//! Canonical RVSDG intermediate representation (`ZirGraph`), α-invariant content hashing,
//! structural validation, and static memory ownership planning.

use thiserror::Error;
use zed_hash::{ContentAddress, FramedHasher};

/// Compact handle for a [`ZirRegion`] inside a [`ZirGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegionId(pub u32);

/// Compact handle for a [`ZirNode`] within its enclosing [`ZirRegion`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Ownership mode assigned by static last-use analysis (Perceus-style RC planning).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OwnershipMode {
    /// Callee or consumer takes ownership and must drop or forward the value.
    Owned,
    /// Consumer borrows the value without incrementing or decrementing RC.
    Borrowed,
}

/// Operation performed by a [`ZirNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZirOp {
    /// 64-bit signed integer constant.
    ConstI64(i64),
    /// Boolean constant.
    ConstBool(bool),
    /// Exact integer addition of two node outputs.
    AddI64,
    /// Exact integer subtraction of two node outputs.
    SubI64,
    /// Exact integer multiplication of two node outputs.
    MulI64,
    /// Tuple construction from input nodes.
    MakeTuple,
    /// Conditional selection `(cond, then_val, else_val)`.
    Select,
}

/// Single node inside a [`ZirRegion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirNode {
    /// Operation discriminant and immediate payload.
    pub op: ZirOp,
    /// Indices of earlier nodes in the same region whose outputs feed this node.
    pub inputs: Vec<NodeId>,
}

/// Acyclic data-dependency region (topologically ordered by [`NodeId`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZirRegion {
    /// Nodes in strict topological order (every input must satisfy `input.0 < node_idx`).
    pub nodes: Vec<ZirNode>,
    /// Output node returned by the region, if non-empty.
    pub result: Option<NodeId>,
}

/// Complete ZIR module graph.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZirGraph {
    /// Regions stored in a flat arena; region 0 is the root region.
    pub regions: Vec<ZirRegion>,
}

/// Structural validation errors for a [`ZirGraph`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ZirError {
    /// Graph has no root region.
    #[error("ZIR graph has no root region")]
    EmptyGraph,
    /// A node references itself or a later node, violating topological DAG ordering.
    #[error("node {node:?} in region {region:?} has non-topological input {input:?}")]
    NonTopologicalInput {
        /// Enclosing region.
        region: RegionId,
        /// Offending node.
        node: NodeId,
        /// Invalid input reference.
        input: NodeId,
    },
    /// Region result handle is out of bounds.
    #[error("region {region:?} result {result:?} is out of bounds")]
    InvalidResult {
        /// Enclosing region.
        region: RegionId,
        /// Out-of-bounds result handle.
        result: NodeId,
    },
    /// Node arity does not match its operation.
    #[error("node {node:?} in region {region:?} expected {expected} inputs, got {got}")]
    ArityMismatch {
        /// Enclosing region.
        region: RegionId,
        /// Offending node.
        node: NodeId,
        /// Expected number of inputs.
        expected: usize,
        /// Actual number of inputs.
        got: usize,
    },
}

/// Static ownership plan for every node input in a [`ZirGraph`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryPlan {
    /// Per-region, per-node, per-input ownership decisions.
    pub input_modes: Vec<Vec<Vec<OwnershipMode>>>,
}

impl ZirGraph {
    /// Validates topological DAG order, arities, and result handles in `O(V + E)`.
    pub fn validate(&self) -> Result<(), ZirError> {
        if self.regions.is_empty() {
            return Err(ZirError::EmptyGraph);
        }
        for (r_idx, region) in self.regions.iter().enumerate() {
            let rid = RegionId(u32::try_from(r_idx).unwrap_or(u32::MAX));
            for (n_idx, node) in region.nodes.iter().enumerate() {
                let nid = NodeId(u32::try_from(n_idx).unwrap_or(u32::MAX));
                if let Some(expected) = fixed_arity(node.op)
                    && node.inputs.len() != expected
                {
                    return Err(ZirError::ArityMismatch {
                        region: rid,
                        node: nid,
                        expected,
                        got: node.inputs.len(),
                    });
                }
                for &inp in &node.inputs {
                    if inp.0 as usize >= n_idx {
                        return Err(ZirError::NonTopologicalInput {
                            region: rid,
                            node: nid,
                            input: inp,
                        });
                    }
                }
            }
            if let Some(res) = region.result
                && (res.0 as usize) >= region.nodes.len()
            {
                return Err(ZirError::InvalidResult {
                    region: rid,
                    result: res,
                });
            }
        }
        Ok(())
    }

    /// Computes a deterministic, domain-separated BLAKE3-256 content address.
    #[must_use]
    pub fn content_address(&self) -> ContentAddress {
        let mut h = FramedHasher::with_domain("zed.zir.v1");
        h.write_u64(self.regions.len() as u64);
        for region in &self.regions {
            h.write_u64(region.nodes.len() as u64);
            for node in &region.nodes {
                hash_op(&mut h, node.op);
                h.write_u64(node.inputs.len() as u64);
                for &inp in &node.inputs {
                    h.write_u32(inp.0);
                }
            }
            match region.result {
                Some(res) => {
                    h.write_tag(1);
                    h.write_u32(res.0);
                }
                None => h.write_tag(0),
            }
        }
        h.finish()
    }

    /// Computes a last-use ownership plan in `O(V + E)`: the final use of each
    /// node output receives [`OwnershipMode::Owned`], earlier uses [`OwnershipMode::Borrowed`].
    #[must_use]
    pub fn plan_memory(&self) -> MemoryPlan {
        let mut input_modes = Vec::with_capacity(self.regions.len());
        for region in &self.regions {
            let mut last_use: Vec<Option<(usize, usize)>> = vec![None; region.nodes.len()];
            for (n_idx, node) in region.nodes.iter().enumerate() {
                for (i_idx, &inp) in node.inputs.iter().enumerate() {
                    if let Some(slot) = last_use.get_mut(inp.0 as usize) {
                        *slot = Some((n_idx, i_idx));
                    }
                }
            }
            let mut region_modes = Vec::with_capacity(region.nodes.len());
            for (n_idx, node) in region.nodes.iter().enumerate() {
                let mut modes = Vec::with_capacity(node.inputs.len());
                for (i_idx, &inp) in node.inputs.iter().enumerate() {
                    let is_returned = region.result == Some(inp);
                    let is_last = !is_returned
                        && last_use.get(inp.0 as usize).copied().flatten() == Some((n_idx, i_idx));
                    modes.push(if is_last {
                        OwnershipMode::Owned
                    } else {
                        OwnershipMode::Borrowed
                    });
                }
                region_modes.push(modes);
            }
            input_modes.push(region_modes);
        }
        MemoryPlan { input_modes }
    }
}

fn fixed_arity(op: ZirOp) -> Option<usize> {
    match op {
        ZirOp::ConstI64(_) | ZirOp::ConstBool(_) => Some(0),
        ZirOp::AddI64 | ZirOp::SubI64 | ZirOp::MulI64 => Some(2),
        ZirOp::Select => Some(3),
        ZirOp::MakeTuple => None,
    }
}

fn hash_op(h: &mut FramedHasher, op: ZirOp) {
    match op {
        ZirOp::ConstI64(v) => {
            h.write_tag(1);
            h.write_i64(v);
        }
        ZirOp::ConstBool(b) => {
            h.write_tag(2);
            h.write_tag(u8::from(b));
        }
        ZirOp::AddI64 => h.write_tag(3),
        ZirOp::SubI64 => h.write_tag(4),
        ZirOp::MulI64 => h.write_tag(5),
        ZirOp::MakeTuple => h.write_tag(6),
        ZirOp::Select => h.write_tag(7),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_hashes_and_plans_ownership() {
        let graph = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(20),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(22),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        };
        assert_eq!(graph.validate(), Ok(()));
        let h1 = graph.content_address();
        let h2 = graph.content_address();
        assert_eq!(h1, h2);

        let plan = graph.plan_memory();
        assert_eq!(
            plan.input_modes[0][2],
            vec![OwnershipMode::Owned, OwnershipMode::Owned]
        );
    }

    #[test]
    fn rejects_all_invalid_graphs_and_hashes_all_ops() {
        assert_eq!(ZirGraph::default().validate(), Err(ZirError::EmptyGraph));

        let bad_arity = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![],
                }],
                result: None,
            }],
        };
        assert!(matches!(
            bad_arity.validate(),
            Err(ZirError::ArityMismatch {
                expected: 2,
                got: 0,
                ..
            })
        ));

        let bad_result = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::ConstBool(true),
                    inputs: vec![],
                }],
                result: Some(NodeId(5)),
            }],
        };
        assert!(matches!(
            bad_result.validate(),
            Err(ZirError::InvalidResult { .. })
        ));

        let bad_order = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(0)],
                }],
                result: Some(NodeId(0)),
            }],
        };
        assert!(matches!(
            bad_order.validate(),
            Err(ZirError::NonTopologicalInput { .. })
        ));

        let rich = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstBool(true),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(10),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(3),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::SubI64,
                        inputs: vec![NodeId(1), NodeId(2)],
                    },
                    ZirNode {
                        op: ZirOp::MulI64,
                        inputs: vec![NodeId(1), NodeId(3)],
                    },
                    ZirNode {
                        op: ZirOp::Select,
                        inputs: vec![NodeId(0), NodeId(3), NodeId(4)],
                    },
                    ZirNode {
                        op: ZirOp::MakeTuple,
                        inputs: vec![NodeId(5)],
                    },
                ],
                result: None,
            }],
        };
        assert_eq!(rich.validate(), Ok(()));
        let _ = rich.content_address();
        let plan = rich.plan_memory();
        assert_eq!(plan.input_modes[0][3][0], OwnershipMode::Borrowed);
        assert_eq!(plan.input_modes[0][4][0], OwnershipMode::Owned);
    }
}
