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

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use zed_intern::Interner;
    use zed_span::Span;

    use super::*;
    use crate::builder::{ModuleBuilder, ParamSpec};
    use crate::ir::{ApplyTarget, ConstVal, ElseArm, PrimOp};
    use crate::rc_borrow::infer_borrows_with_liveness;
    use crate::rc_liveness::analyze_liveness;
    use crate::{EdgeFact, ZirType, plan_module_rc, verify_rc_balance};

    fn ok<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
        r.expect("valid test ZIR")
    }

    #[test]
    fn demand_list_rmq_and_duplicate_tin_merge() {
        let mut pairs = Vec::new();
        for i in 0u32..24 {
            pairs.push((i * 2, if i == 11 { 1 } else { 5 + (i % 4) }));
        }
        pairs.push((22, 0));
        pairs.push((22, 9));
        let dl = DemandList::from_pairs(pairs);
        let small = DemandList::from_pairs(vec![(4, 3), (4, 1), (8, 5)]);
        assert!(
            dl.ctd_min.len() > 1
                && !dl.has_demand_in(100, 120, 10)
                && dl.has_demand_in(0, 48, 0)
                && dl.has_demand_in(20, 24, 0)
                && !dl.has_demand_in(0, 20, 2)
                && dl.has_demand_in(0, 20, 6)
                && small.ctd_min.len() == 1
                && small.has_demand_in(4, 10, 1)
                && !small.has_demand_in(5, 10, 2)
        );
    }

    #[test]
    fn owned_demand_index_and_else_restitute_dead_arm_and_post_load_param() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let nf = interner.intern("notFound");
        let spent = interner.intern("spentErr");
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let arr_f = EdgeFact::typed(arr_t.clone());
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
        let sp_f = EdgeFact::typed(ZirType::Atom(Some(spent)));
        let res_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t,
            ZirType::Atom(Some(nf)),
            ZirType::Atom(Some(spent)),
        ]));

        let mut b = ModuleBuilder::new();
        let (callee, cr, cp) = ok(b.begin_function(
            interner.intern("c"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            false,
            sp,
        ));
        let (cb0, _) = ok(b.create_region(RegionKind::GammaBranch, &[]));
        let (_, cnf) = ok(b.emit_const(cb0, ConstVal::Atom(nf), nf_f.clone(), sp));
        ok(b.set_region_results(cb0, &[cnf]));
        let (cb1, _) = ok(b.create_region(RegionKind::GammaBranch, &[]));
        let (_, _) = ok(b.emit_prim(cb1, PrimOp::ArrayPush, &[cp[0], cp[2]], arr_f.clone(), sp));
        let (_, csp) = ok(b.emit_const(cb1, ConstVal::Atom(spent), sp_f.clone(), sp));
        ok(b.set_region_results(cb1, &[csp]));
        let (_, cg) = ok(b.emit_gamma(
            cr,
            cp[1],
            &[],
            &[cb0, cb1],
            std::slice::from_ref(&res_f),
            sp,
        ));
        ok(b.set_region_results(cr, &[cg[0]]));

        // Function 1: exercises Gamma + ElseHandle owned demand + dead non-restituted arm.
        let (_, mr, mp) = ok(b.begin_function(
            interner.intern("m"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        ));
        let (eb, _) = ok(b.create_region(RegionKind::ElseBody, &[]));
        let (_, cv) = ok(b.emit_apply(
            eb,
            ApplyTarget::Direct(callee),
            &[mp[0], mp[2], mp[3]],
            std::slice::from_ref(&res_f),
            sp,
        ));
        ok(b.set_region_results(eb, &[cv[0]]));
        let (h_nf, _) =
            ok(b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())]));
        ok(b.set_region_results(h_nf, &[mp[0]]));
        let (h_sp, _) = ok(b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(sp_f)]));
        let (_, ea) = ok(b.emit_prim(h_sp, PrimOp::ArrayMake, &[], arr_f.clone(), sp));
        ok(b.set_region_results(h_sp, &[ea]));
        let (b0, _) = ok(b.create_region(RegionKind::GammaBranch, &[]));
        let (_, eh_out) = ok(b.emit_else_handle(
            b0,
            eb,
            &[
                ElseArm {
                    atom: nf,
                    handler: h_nf,
                },
                ElseArm {
                    atom: spent,
                    handler: h_sp,
                },
            ],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        ));
        ok(b.set_region_results(b0, &[eh_out[0]]));
        let (b1, _) = ok(b.create_region(RegionKind::GammaBranch, &[]));
        ok(b.set_region_results(b1, &[mp[1]]));
        let (_, g_out) =
            ok(b.emit_gamma(mr, mp[2], &[], &[b0, b1], std::slice::from_ref(&arr_f), sp));
        ok(b.set_region_results(mr, &[g_out[0]]));

        // Function 2: forwarded ElseHandle param with LoadParam after call (rc_restitute_else:265).
        let (_, fr, fp) = ok(b.begin_function(
            interner.intern("f_lp"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(bool_f),
                ParamSpec::new(int_f),
            ],
            true,
            sp,
        ));
        let (eb2, eb2_p) =
            ok(b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())]));
        let (_, cv2) = ok(b.emit_apply(
            eb2,
            ApplyTarget::Direct(callee),
            &[eb2_p[0], fp[1], fp[2]],
            &[res_f],
            sp,
        ));
        let (_, lp2) = ok(b.emit_load_param(eb2, 0, arr_f.clone(), sp));
        let (_, _) = ok(b.emit_prim(
            eb2,
            PrimOp::ArrayLen,
            &[lp2],
            EdgeFact::typed(ZirType::Int),
            sp,
        ));
        ok(b.set_region_results(eb2, &[cv2[0]]));
        let (h2, h2_p) = ok(b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(nf_f), ParamSpec::new(arr_f.clone())],
        ));
        ok(b.set_region_results(h2, &[h2_p[1]]));
        let (_, eh2) = ok(b.emit_else_handle(
            fr,
            eb2,
            &[ElseArm {
                atom: nf,
                handler: h2,
            }],
            None,
            &[fp[0]],
            &[arr_f],
            sp,
        ));
        ok(b.set_region_results(fr, &[eh2[0]]));

        let module = b.finish();
        let liveness = ok(analyze_liveness(&module));
        let borrows = ok(infer_borrows_with_liveness(&module, &liveness));
        let idx = OwnedDemandIndex::build(&module, &liveness, &borrows);
        let cands: BTreeSet<ValueId> = [mp[0], mp[1]].into_iter().collect();
        let dem = idx.branches_demand_owned(&liveness, &[b0, b1], &cands);
        let rc = ok(plan_module_rc(&module));
        ok(verify_rc_balance(&module, &rc));
        assert!(
            idx.region_demands(&liveness, mr, mp[0])
                && idx.region_demands(&liveness, mr, mp[1])
                && !idx.region_demands(&liveness, mr, ValueId(999))
                && dem.contains(&mp[0])
                && dem.contains(&mp[1])
                && region_demands_owned(&module, &liveness, &borrows, mr, mp[0])
                && region_demands_owned(&module, &liveness, &borrows, mr, mp[1])
                && !region_demands_owned(&module, &liveness, &borrows, mr, mp[2])
                && !rc.restituted_calls.is_empty()
        );
    }
}
