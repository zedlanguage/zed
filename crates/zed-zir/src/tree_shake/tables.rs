//! Dense old-to-new arena handle lookup tables for [`crate::tree_shake`].

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::error::ZirError;
use crate::ir::{FuncId, NodeId, RegionId, ValueId, ValueOrigin, ZirModule};

use super::Reachability;

/// Dense old-to-new handle lookup tables built in `O(F + R + N + V)`.
pub(super) struct RemapTables {
    pub(super) funcs: Vec<Option<FuncId>>,
    pub(super) regions: Vec<Option<RegionId>>,
    pub(super) nodes: Vec<Option<NodeId>>,
    pub(super) values: Vec<Option<ValueId>>,
    pub(super) dag_schedules: Vec<Option<u32>>,
}

impl RemapTables {
    pub(super) fn build(module: &ZirModule, reach: &Reachability) -> Result<Self, ZirError> {
        let funcs = build_func_remap(&reach.funcs);
        let regions = build_region_remap(&reach.regions);
        let nodes = build_node_remap(&reach.nodes);
        let values = build_value_remap(module, reach)?;
        Ok(Self {
            funcs,
            regions,
            nodes,
            values,
            dag_schedules: Vec::new(),
        })
    }

    pub(super) fn remap_func(&self, func: FuncId) -> Result<FuncId, ZirError> {
        self.funcs
            .get(func.index())
            .copied()
            .flatten()
            .ok_or(ZirError::FuncOutOfBounds {
                func,
                count: self.funcs.len(),
            })
    }

    pub(super) fn remap_region(&self, region: RegionId) -> Result<RegionId, ZirError> {
        self.regions
            .get(region.index())
            .copied()
            .flatten()
            .ok_or(ZirError::RegionOutOfBounds {
                region,
                count: self.regions.len(),
            })
    }

    pub(super) fn remap_value(&self, value: ValueId) -> Result<ValueId, ZirError> {
        self.values
            .get(value.index())
            .copied()
            .flatten()
            .ok_or(ZirError::ValueOutOfBounds {
                value,
                count: self.values.len(),
            })
    }

    /// Total remapper for handles already proved live during reachability traversal.
    #[inline]
    pub(super) fn live_func(&self, func: FuncId) -> FuncId {
        self.funcs[func.index()].unwrap_or(func)
    }

    /// Total remapper for regions already proved live during reachability traversal.
    #[inline]
    pub(super) fn live_region(&self, region: RegionId) -> RegionId {
        self.regions[region.index()].unwrap_or(region)
    }

    /// Total remapper for nodes already proved live during reachability traversal.
    #[inline]
    pub(super) fn live_node(&self, node: NodeId) -> NodeId {
        self.nodes[node.index()].unwrap_or(node)
    }
}

fn build_func_remap(live: &[bool]) -> Vec<Option<FuncId>> {
    let mut out = Vec::with_capacity(live.len());
    let mut next: u32 = 0;
    for &keep in live {
        if keep {
            out.push(Some(FuncId(next)));
            next += 1;
        } else {
            out.push(None);
        }
    }
    out
}

fn build_region_remap(live: &[bool]) -> Vec<Option<RegionId>> {
    let mut out = Vec::with_capacity(live.len());
    let mut next: u32 = 0;
    for &keep in live {
        if keep {
            out.push(Some(RegionId(next)));
            next += 1;
        } else {
            out.push(None);
        }
    }
    out
}

fn build_node_remap(live: &[bool]) -> Vec<Option<NodeId>> {
    let mut out = Vec::with_capacity(live.len());
    let mut next: u32 = 0;
    for &keep in live {
        if keep {
            out.push(Some(NodeId(next)));
            next += 1;
        } else {
            out.push(None);
        }
    }
    out
}

fn build_value_remap(
    module: &ZirModule,
    reach: &Reachability,
) -> Result<Vec<Option<ValueId>>, ZirError> {
    let mut out = vec![None; module.values.len()];
    let mut next: u32 = 0;
    for (vid, def) in module.values.iter_enumerated() {
        let Some(&region_live) = reach.regions.get(def.region.index()) else {
            return Err(ZirError::RegionOutOfBounds {
                region: def.region,
                count: module.regions.len(),
            });
        };
        if !region_live {
            continue;
        }
        if let ValueOrigin::NodeOutput { node, .. } = def.origin {
            let Some(&node_live) = reach.nodes.get(node.index()) else {
                return Err(ZirError::NodeOutOfBounds {
                    node,
                    count: module.nodes.len(),
                });
            };
            if !node_live {
                continue;
            }
        }
        out[vid.index()] = Some(ValueId(next));
        next += 1;
    }
    Ok(out)
}
