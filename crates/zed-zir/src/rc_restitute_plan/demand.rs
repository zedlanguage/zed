//! `O((V + E) log V)` owned-demand index for `Gamma`/`ElseHandle` outer-capture moves
//! (`PB10 NEW-P1-2` and `P1-1`).

use std::collections::BTreeSet;

use zed_ds::Id;

use crate::ir::{NodeKind, RegionId, RegionKind, ValueId, ZirModule};
use crate::rc_borrow::BorrowPlan;
use crate::rc_liveness::ModuleLiveness;
use crate::rc_plan::OwnershipMode;

/// Per-value sparse-table RMQ over Euler-tour timestamps of regions that directly
/// demand `vid` owned, keyed by each region's highest `GammaBranch`/`ElseBody` chain root depth.
struct DemandList {
    tins: Vec<u32>,
    ctd_min: Vec<Vec<u32>>,
}

impl DemandList {
    fn from_pairs(mut pairs: Vec<(u32, u32)>) -> Self {
        pairs.sort_unstable_by_key(|&(t, _)| t);
        let mut tins: Vec<u32> = Vec::new();
        let mut ctds: Vec<u32> = Vec::new();
        for (t, ctd) in pairs {
            if tins.last() == Some(&t) {
                if let Some(last) = ctds.last_mut() {
                    *last = (*last).min(ctd);
                }
            } else {
                tins.push(t);
                ctds.push(ctd);
            }
        }
        let ctd_min = if ctds.len() > 16 {
            build_rmq_min(&ctds)
        } else {
            vec![ctds]
        };
        Self { tins, ctd_min }
    }

    fn has_demand_in(&self, lo_t: u32, hi_t: u32, root_depth: u32) -> bool {
        let start = self.tins.partition_point(|&t| t < lo_t);
        let end = self.tins.partition_point(|&t| t < hi_t);
        if start >= end {
            return false;
        }
        if self.ctd_min.len() == 1 {
            return self.ctd_min[0][start..end]
                .iter()
                .any(|&ctd| ctd <= root_depth);
        }
        let len = end - start;
        let k = (usize::BITS - 1 - len.leading_zeros()) as usize;
        let span = 1usize << k;
        let min_ctd = self.ctd_min[k][start].min(self.ctd_min[k][end - span]);
        min_ctd <= root_depth
    }
}

fn build_rmq_min(base: &[u32]) -> Vec<Vec<u32>> {
    let n = base.len();
    let levels = (usize::BITS - n.leading_zeros()) as usize;
    let mut tbl = Vec::with_capacity(levels);
    tbl.push(base.to_vec());
    for k in 1..levels {
        let prev = &tbl[k - 1];
        let half = 1usize << (k - 1);
        let len = n + 1 - (1usize << k);
        let mut row = Vec::with_capacity(len);
        for i in 0..len {
            row.push(prev[i].min(prev[i + half]));
        }
        tbl.push(row);
    }
    tbl
}

/// Module-wide `O(log deg)` oracle answering whether descending through `GammaBranch`
/// and `ElseBody` regions from `root_rid` reaches an owned demand for `ov`.
pub(crate) struct OwnedDemandIndex {
    per_val: Vec<Option<DemandList>>,
}

impl OwnedDemandIndex {
    /// Builds the owned-demand index in `O((V + E) log V)` once per module.
    pub(crate) fn build(
        module: &ZirModule,
        liveness: &ModuleLiveness,
        borrows: &BorrowPlan,
    ) -> Self {
        let r_count = module.regions.len();
        let mut chain_top = vec![0u32; r_count];
        for &rid in liveness.region_postorder.iter().rev() {
            let depth = liveness.region_depth(rid);
            let is_chain = module
                .regions
                .get(rid)
                .is_some_and(|r| matches!(r.kind, RegionKind::GammaBranch | RegionKind::ElseBody));
            chain_top[rid.index()] = if is_chain {
                liveness
                    .region_parent(rid)
                    .map_or(depth, |p| chain_top[p.index()])
            } else {
                depth
            };
        }

        let mut raw: Vec<Vec<(u32, u32)>> = vec![Vec::new(); module.values.len()];
        for (rid, reg) in module.regions.iter_enumerated() {
            let (tin, _) = liveness.region_tin_tout(rid);
            let ctd = chain_top[rid.index()];
            for &res in &reg.results {
                if let Some(slot) = raw.get_mut(res.index()) {
                    slot.push((tin, ctd));
                }
            }
            for &nid in &reg.nodes {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                let modes = borrows.node_inputs(nid);
                for (s, &inp) in ins.iter().enumerate() {
                    if modes.get(s).copied() == Some(OwnershipMode::Owned)
                        && let Some(slot) = raw.get_mut(inp.index())
                    {
                        slot.push((tin, ctd));
                    }
                }
            }
        }
        let per_val = raw
            .into_iter()
            .map(|pairs| (!pairs.is_empty()).then(|| DemandList::from_pairs(pairs)))
            .collect();
        Self { per_val }
    }

    /// Returns `true` iff any `GammaBranch`/`ElseBody`-reachable descendant of `root_rid`
    /// demands `ov` as an `Owned` input or region result (`O(log deg(ov))`).
    pub(crate) fn region_demands(
        &self,
        liveness: &ModuleLiveness,
        root_rid: RegionId,
        ov: ValueId,
    ) -> bool {
        let Some(Some(list)) = self.per_val.get(ov.index()) else {
            return false;
        };
        let (lo, hi) = liveness.region_tin_tout(root_rid);
        let root_d = liveness.region_depth(root_rid);
        list.has_demand_in(lo, hi, root_d)
    }

    /// Evaluates owned demand across all `brs` for every candidate in `cands` in
    /// `O(|cands| * |brs| * log deg)`.
    pub(crate) fn branches_demand_owned(
        &self,
        liveness: &ModuleLiveness,
        brs: &[RegionId],
        cands: &BTreeSet<ValueId>,
    ) -> BTreeSet<ValueId> {
        let mut demanded = BTreeSet::new();
        for &ov in cands {
            if brs.iter().any(|&br| self.region_demands(liveness, br, ov)) {
                demanded.insert(ov);
            }
        }
        demanded
    }
}

/// Single-value subtree owned-demand query used during outcome row evaluation
/// before [`OwnedDemandIndex`] is constructed.
pub(crate) fn region_demands_owned(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    root_rid: RegionId,
    ov: ValueId,
) -> bool {
    let mut stack = vec![root_rid];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if reg.results.contains(&ov) {
            return true;
        }
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            let modes = borrows.node_inputs(nid);
            if ins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == ov && modes.get(s).copied() == Some(OwnershipMode::Owned))
            {
                return true;
            }
            match node.kind {
                NodeKind::Gamma { branches } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        if liveness.region_subtree_uses(br, ov) {
                            stack.push(br);
                        }
                    }
                }
                NodeKind::ElseHandle { body, .. } if liveness.region_subtree_uses(body, ov) => {
                    stack.push(body);
                }
                _ => {}
            }
        }
    }
    false
}
