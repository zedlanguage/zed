//! Fail-closed structural, security, stratum, and Kahn topological validation
//! for [`crate::reactive_dag::ReactiveDag`].

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use super::model::{ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp, RtStratum};

pub(super) type TopoBuild = (Vec<RtNodeId>, Vec<u32>, Vec<Vec<RtNodeId>>);

/// Validates dense node IDs, bounds, Axis-4 security ceilings, and stratum monotonicity.
pub(super) fn validate_specs(
    specs: &[RtNodeSpec],
    outputs: &[RtNodeId],
) -> Result<(), ReactiveDagError> {
    let n = specs.len();
    for (idx, s) in specs.iter().enumerate() {
        if s.id.index() != idx {
            return Err(ReactiveDagError::NonDenseNodeId {
                index: idx,
                found: s.id.0,
            });
        }
        if s.is_secret
            && (matches!(
                s.action,
                RtAction::StaticLut | RtAction::MemoCheckpoint { .. }
            ) || matches!(s.op, RtOp::StaticLutLookup { .. }))
        {
            return Err(ReactiveDagError::SecurityViolation {
                node: s.id.0,
                detail: "`@cryptosafe`/`#secret` nodes cannot use StaticLut or MemoCheckpoint",
            });
        }
        if matches!(s.op, RtOp::InputSlot(_)) && matches!(s.action, RtAction::MemoCheckpoint { .. })
        {
            return Err(ReactiveDagError::StratumViolation {
                node: s.id.0,
                detail: "InputSlot nodes cannot use MemoCheckpoint",
            });
        }
        if s.stratum == RtStratum::Static && matches!(s.op, RtOp::InputSlot(_)) {
            return Err(ReactiveDagError::StratumViolation {
                node: s.id.0,
                detail: "Static nodes cannot read dynamic InputSlot values",
            });
        }
        for &inp in &s.inputs {
            let Some(dep) = specs.get(inp.index()) else {
                return Err(ReactiveDagError::NodeOutOfBounds {
                    node: inp.0,
                    count: n,
                });
            };
            if dep.stratum > s.stratum {
                return Err(ReactiveDagError::StratumViolation {
                    node: s.id.0,
                    detail: "node stratum cannot be lower than an input node stratum",
                });
            }
            if dep.is_secret && !s.is_secret {
                return Err(ReactiveDagError::SecurityViolation {
                    node: s.id.0,
                    detail: "node depending on a `#secret` input must also be marked `is_secret`",
                });
            }
        }
    }
    for &oid in outputs {
        if oid.index() >= n {
            return Err(ReactiveDagError::NodeOutOfBounds {
                node: oid.0,
                count: n,
            });
        }
    }
    Ok(())
}

/// Computes iterative `O(V + E)` Kahn topological order, node ranks, and dependent lists.
pub(super) fn build_topo_and_dependents(
    specs: &[RtNodeSpec],
) -> Result<TopoBuild, ReactiveDagError> {
    let n = specs.len();
    let mut indeg = vec![0usize; n];
    let mut dependents = vec![Vec::new(); n];
    for s in specs {
        indeg[s.id.index()] = s.inputs.len();
        for &inp in &s.inputs {
            dependents[inp.index()].push(s.id);
        }
    }
    let mut queue: VecDeque<RtNodeId> = VecDeque::new();
    for (i, &d) in indeg.iter().enumerate() {
        if d == 0 {
            queue.push_back(RtNodeId(i as u32));
        }
    }
    let mut topo_order = Vec::with_capacity(n);
    let mut topo_rank = vec![0u32; n];
    while let Some(u) = queue.pop_front() {
        topo_rank[u.index()] = topo_order.len() as u32;
        topo_order.push(u);
        for &v in &dependents[u.index()] {
            indeg[v.index()] -= 1;
            if indeg[v.index()] == 0 {
                queue.push_back(v);
            }
        }
    }
    if topo_order.len() != n {
        return Err(ReactiveDagError::CycleDetected);
    }
    Ok((topo_order, topo_rank, dependents))
}
