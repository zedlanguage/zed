//! `O(L)` parent-to-child lambda nesting edge propagation for multi-level nested
//! `Lambda` trees (strictly `O(V + E)` nodes and edges, zero auxiliary CSR nodes).

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId};

use crate::share_graph::RegionShareMeta;

/// Emits one directed `parent_lam_val -> child_lam_val` CSR edge per nested
/// lambda so sharing propagates cleanly down any lambda tree in `O(L)` time
/// and `O(L)` memory without auxiliary binary-lifting tables.
pub(crate) fn emit_lambda_nesting_edges(meta: &RegionShareMeta, gb: &mut DiGraphBuilder) {
    for info in &meta.lambdas {
        if let (Some(parent_idx), Some(child_val)) = (info.parent, info.val)
            && let Some(parent_val) = meta.lambdas.get(parent_idx as usize).and_then(|p| p.val)
            && parent_val != child_val
        {
            gb.add_edge(DsNodeId(parent_val.0), DsNodeId(child_val.0));
        }
    }
}
