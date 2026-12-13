//! Per-function `@cryptosafe` region and node protection masks for `zed-opt`.
//!
//! Computes the transitive set of regions and nodes reachable from any function
//! listed in `module.cryptosafe_funcs` in strictly `O(V + E)` iterative time
//! (zero allocation when `module.cryptosafe_funcs` is empty), so non-CT
//! algebraic laws and Weld fusion skip `@cryptosafe` functions while still
//! optimizing sibling public functions in the same module.

use zed_ds::Id;
use zed_zir::{RegionId, ZirModule};

use super::purity_cache::for_each_child_region;

/// Returns a dense `RegionId -> bool` mask marking every region transitively
/// belonging to any function in `module.cryptosafe_funcs`.
///
/// Returns an empty `Vec` in `O(1)` when `module.cryptosafe_funcs` is empty.
pub(crate) fn build_cryptosafe_regions(module: &ZirModule) -> Vec<bool> {
    if module.cryptosafe_funcs.is_empty() {
        return Vec::new();
    }
    let mut marked = vec![false; module.regions.len()];
    let mut stack: Vec<RegionId> = Vec::with_capacity(module.cryptosafe_funcs.len());
    for &fid in &module.cryptosafe_funcs {
        if let Some(func) = module.funcs.get(fid)
            && let Some(slot) = marked.get_mut(func.body.index())
            && !*slot
        {
            *slot = true;
            stack.push(func.body);
        }
    }
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                for_each_child_region(module, nid, |child| {
                    if let Some(slot) = marked.get_mut(child.index())
                        && !*slot
                    {
                        *slot = true;
                        stack.push(child);
                    }
                });
            }
        }
    }
    marked
}

/// Returns a dense `NodeId -> bool` mask marking every node whose enclosing
/// region belongs to a `@cryptosafe` function.
///
/// Returns an empty `Vec` in `O(1)` when `module.cryptosafe_funcs` is empty.
pub(crate) fn build_cryptosafe_nodes(module: &ZirModule) -> Vec<bool> {
    let cs_regions = build_cryptosafe_regions(module);
    if cs_regions.is_empty() {
        return Vec::new();
    }
    let mut nodes = vec![false; module.nodes.len()];
    for (nid, node) in module.nodes.iter_enumerated() {
        if cs_regions
            .get(node.region.index())
            .copied()
            .unwrap_or(false)
        {
            nodes[nid.index()] = true;
        }
    }
    nodes
}

#[cfg(test)]
#[path = "cryptosafe_tests.rs"]
mod tests;
