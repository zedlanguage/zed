//! `O(V + E)` call-graph SCC analysis for shared `@fuel(n)` runtime counters
//! across self-recursive and mutually recursive functions (`0` `unsafe`).

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};

use crate::ssa_lower_frame::push_child_regions;

use super::FuelLimits;

/// Module-wide fueled SCC partition and SCC-expanded [`FuelLimits`].
#[derive(Clone, Debug, Default)]
pub(crate) struct FuelSccPlan {
    /// Effective per-function entry fuel budgets (propagated across mutual SCCs).
    pub(crate) effective: FuelLimits,
    /// Maps every function belonging to a fueled SCC to its dense SCC ID.
    scc_of: FastHashMap<FuncId, u32>,
}

impl FuelSccPlan {
    /// Computes call-graph SCCs in `O(V + E)` and propagates fuel limits across
    /// every strongly connected component that contains at least one fueled member.
    #[must_use]
    pub(crate) fn build(zir: &ZirModule, fuel: &FuelLimits) -> Self {
        if fuel.is_empty() || zir.funcs.is_empty() {
            return Self::default();
        }
        let n = zir.funcs.len();
        let mut gb = DiGraphBuilder::with_nodes(n);
        let mut reg_work: Vec<RegionId> = Vec::new();
        let mut child_buf: Vec<RegionId> = Vec::new();
        for (fid, fdef) in zir.funcs.iter_enumerated() {
            let src = DsNodeId(fid.0);
            reg_work.clear();
            reg_work.push(fdef.body);
            while let Some(rid) = reg_work.pop() {
                if let Some(reg) = zir.regions.get(rid) {
                    for &nid in &reg.nodes {
                        if let Some(node) = zir.nodes.get(nid) {
                            match node.kind {
                                NodeKind::Apply {
                                    target: ApplyTarget::Direct(callee),
                                } if callee.index() < n => {
                                    gb.add_edge(src, DsNodeId(callee.0));
                                }
                                NodeKind::Lambda { body, .. } => {
                                    reg_work.push(body);
                                }
                                kind => {
                                    child_buf.clear();
                                    push_child_regions(zir, kind, &mut child_buf);
                                    reg_work.extend_from_slice(&child_buf);
                                }
                            }
                        }
                    }
                }
            }
        }

        let graph = gb.build();
        let sccs = tarjan_scc(&graph);
        let mut effective = fuel.clone();
        let mut scc_of = FastHashMap::default();
        for (comp_idx, comp) in sccs.components.iter().enumerate() {
            let min_limit = comp
                .iter()
                .filter_map(|&u| fuel.limit_of(FuncId(u.0)))
                .min();
            if let Some(scc_limit) = min_limit {
                let scc_id = comp_idx as u32;
                for &u in comp {
                    let fid = FuncId(u.0);
                    scc_of.insert(fid, scc_id);
                    if effective.limit_of(fid).is_none() {
                        effective.insert(fid, scc_limit);
                    }
                }
            }
        }
        Self { effective, scc_of }
    }

    /// Returns the dense SCC ID assigned to `fid`.
    #[must_use]
    pub(crate) fn scc_id_of(&self, fid: FuncId) -> u32 {
        self.scc_of.get(&fid).copied().unwrap_or(fid.0)
    }

    /// Returns `true` when `caller` and `callee` belong to the same fueled SCC
    /// and therefore share a single stack fuel counter pointer.
    #[must_use]
    pub(crate) fn in_same_scc(&self, caller: FuncId, callee: FuncId) -> bool {
        if caller == callee {
            return self.effective.limit_of(caller).is_some();
        }
        match (self.scc_of.get(&caller), self.scc_of.get(&callee)) {
            (Some(&a), Some(&b)) => a == b,
            _ => false,
        }
    }
}
