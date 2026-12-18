//! Dense old-to-new arena handle lookup tables and canonical constant keys
//! for [`crate::tree_shake`].

#![forbid(unsafe_code)]

use std::hash::{Hash, Hasher};

use zed_ds::Id;

use crate::error::ZirError;
use crate::ir::{ConstVal, FuncId, NodeId, RegionId, ValueId, ValueOrigin, ZirModule};

use super::Reachability;

/// Zero-copy hashable reference key for deduplicating identical [`ConstVal`]
/// entries in `O(1)` amortized time during constant-pool compaction.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct ConstValRef<'a>(pub(super) &'a ConstVal);

impl Hash for ConstValRef<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self.0 {
            ConstVal::Unit => 0u8.hash(state),
            ConstVal::Bool(b) => {
                1u8.hash(state);
                b.hash(state);
            }
            ConstVal::Int(i) => {
                2u8.hash(state);
                i.hash(state);
            }
            ConstVal::Rat(r) => {
                3u8.hash(state);
                r.hash(state);
            }
            ConstVal::F64(f) => {
                4u8.hash(state);
                f.hash(state);
            }
            ConstVal::F32(f) => {
                5u8.hash(state);
                f.hash(state);
            }
            ConstVal::Str(s) => {
                6u8.hash(state);
                s.hash(state);
            }
            ConstVal::Bytes(bs) => {
                7u8.hash(state);
                bs.hash(state);
            }
            ConstVal::Atom(sym) => {
                8u8.hash(state);
                sym.hash(state);
            }
        }
    }
}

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

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use zed_intern::Interner;
    use zed_num::{CanonF32, CanonF64, Int, Rat};

    use super::*;
    use crate::ir::{Region, RegionKind, ValueDef};

    #[test]
    fn const_val_ref_hashes_and_distinguishes_all_variants() {
        let mut interner = Interner::new();
        let sym = interner.intern("k");
        let Ok(rat) = Rat::new(Int::from(1), Int::from(3)) else {
            return;
        };
        let vals = [
            ConstVal::Unit,
            ConstVal::Bool(true),
            ConstVal::Int(Int::from(7)),
            ConstVal::Rat(rat),
            ConstVal::F64(CanonF64::new(0.0)),
            ConstVal::F64(CanonF64::new(-0.0)),
            ConstVal::F32(CanonF32::new(1.5)),
            ConstVal::Str("s".to_owned()),
            ConstVal::Bytes(vec![1, 2]),
            ConstVal::Atom(sym),
        ];
        let mut set: HashSet<ConstValRef<'_>> = HashSet::new();
        for v in &vals {
            assert!(set.insert(ConstValRef(v)));
        }
        assert_eq!(set.len(), vals.len());
        for v in &vals {
            assert!(!set.insert(ConstValRef(v)));
        }
    }

    #[test]
    fn build_value_remap_rejects_out_of_bounds_node_output() {
        let mut module = ZirModule::new();
        let region = module.regions.push(Region {
            kind: RegionKind::Function,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        let _ = module.values.push(ValueDef {
            region,
            origin: ValueOrigin::NodeOutput {
                node: NodeId(99),
                index: 0,
            },
            name: None,
        });
        let reach = Reachability {
            funcs: Vec::new(),
            regions: vec![true],
            nodes: Vec::new(),
            live_funcs: 0,
            live_regions: 1,
            live_nodes: 0,
        };
        assert!(matches!(
            RemapTables::build(&module, &reach),
            Err(ZirError::NodeOutOfBounds {
                node: NodeId(99),
                count: 0,
            })
        ));
    }
}
