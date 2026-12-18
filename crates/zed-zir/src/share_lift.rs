//! `O(L)` parent-to-child lambda nesting edge propagation and zero-seed
//! sequential fast-path detection for [`crate::share_analyze`] (`O(V + E)`).

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId};

use crate::ir::{NodeKind, ZirModule};
use crate::share::ShareRoots;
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

/// Returns `true` iff `module` and `roots` contain at least one parallel scope,
/// shared value seed, parallel entrypoint, or inter-thread port boundary.
/// When `false`, every value is provably `ShareMode::Local` with zero promotions.
pub(crate) fn has_any_sharing_seed(
    module: &ZirModule,
    roots: &ShareRoots,
    meta: &RegionShareMeta,
) -> bool {
    !roots.shared_values.is_empty()
        || !roots.parallel_regions.is_empty()
        || !roots.parallel_nodes.is_empty()
        || !roots.parallel_funcs.is_empty()
        || meta.func_is_parallel_entry.iter().any(|&p| p)
        || meta.region_parallel.iter().any(|&p| p)
        || (roots.ports_share_values
            && module
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. })))
}
