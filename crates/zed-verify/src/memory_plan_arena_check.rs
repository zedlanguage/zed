//! Independent tiny-TCB Layer-0/1 verifier for [`StaticPlacement::RegionArena`] and
//! [`StaticPlacement::StackLocal`] claims (`design/05-10` §3.2–§3.3, UMP-3B).
//!
//! Strictly TCB-isolated: depends only on `zed-ds`/`zed-zir`, never `plan_region_arenas`.

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_zir::memory_plan::classify::{
    allows_branch_drop_stack_local, borrowed_slot_may_retain, is_stack_local_eligible_node,
};
use zed_zir::{
    EdgeFact, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, RcOp, RegionId, StaticMemoryPlan,
    StaticPlacement, ValueId, ValueOrigin, ZirModule, is_arena_fresh_alloc,
};

use crate::memory_plan_arena_graph::{VerifyFlowGraph, VerifyRegionIndex};
use crate::memory_plan_check::MemoryPlanCertError;

/// Summary audit returned by [`verify_region_arena_placements`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RegionArenaAuditReport {
    /// Verified `RegionArena` values.
    pub verified_arena_values: usize,
    /// Distinct enclosing regions owning verified arena values.
    pub verified_arena_regions: usize,
}

#[derive(Clone, Copy)]
struct CompSummary {
    escaped: bool,
    shallowest_reg: RegionId,
    max_theta_depth: u32,
    min_result_depth: u32,
}

fn reject_placement(value: ValueId, claimed: StaticPlacement) -> MemoryPlanCertError {
    MemoryPlanCertError::UnsoundPlacementClaim {
        value,
        claimed,
        proved: StaticPlacement::Heap,
    }
}
fn reject_stack(value: ValueId, enclosing_region: RegionId) -> MemoryPlanCertError {
    reject_placement(value, StaticPlacement::StackLocal { enclosing_region })
}

fn component_dominates_uses(
    module: &ZirModule,
    ridx: &VerifyRegionIndex,
    flow: &VerifyFlowGraph,
    shallowest: RegionId,
    members: &[usize],
) -> bool {
    for &cur in members {
        let def_reg = module
            .values
            .get(ValueId(cur as u32))
            .map_or(shallowest, |v| v.region);
        if !ridx.is_ancestor(shallowest, def_reg) {
            return false;
        }
        for &ur in &flow.val_use_regions[cur] {
            if !ridx.is_ancestor(shallowest, ur) {
                return false;
            }
        }
    }
    true
}

fn analyze_component_bfs(
    start: usize,
    comp_id: u32,
    module: &ZirModule,
    ridx: &VerifyRegionIndex,
    flow: &VerifyFlowGraph,
    comp_of: &mut [u32],
    queue: &mut Vec<usize>,
) -> CompSummary {
    comp_of[start] = comp_id;
    queue.clear();
    queue.push(start);
    let (mut head, mut escaped) = (0, false);
    let mut shallowest = module
        .values
        .get(ValueId(start as u32))
        .map_or(RegionId(0), |v| v.region);
    let (mut max_theta_depth, mut min_result_depth) = (0u32, u32::MAX);
    while head < queue.len() {
        let cur = queue[head];
        head += 1;
        escaped |= flow.hard_escape[cur];
        let def_reg = module
            .values
            .get(ValueId(cur as u32))
            .map_or(shallowest, |v| v.region);
        if ridx.depth[def_reg.index()] < ridx.depth[shallowest.index()] {
            shallowest = def_reg;
        }
        if let Some(t) = ridx.nearest_theta[def_reg.index()] {
            max_theta_depth = max_theta_depth.max(ridx.depth[t.index()]);
        }
        for &rr in &flow.val_res_regions[cur] {
            min_result_depth = min_result_depth.min(ridx.depth[rr.index()]);
        }
        for &ur in &flow.val_use_regions[cur] {
            if ridx.depth[ur.index()] < ridx.depth[shallowest.index()] {
                shallowest = ur;
            }
        }
        for &nbr in &flow.adj[cur] {
            if comp_of[nbr] == 0 {
                comp_of[nbr] = comp_id;
                queue.push(nbr);
            }
        }
    }
    if !escaped && !component_dominates_uses(module, ridx, flow, shallowest, queue) {
        escaped = true;
    }
    CompSummary {
        escaped,
        shallowest_reg: shallowest,
        max_theta_depth,
        min_result_depth,
    }
}

/// Independently verifies every [`StaticPlacement::RegionArena`] claim in `plan` in `O(V + E)` time.
///
/// # Errors
/// Returns [`MemoryPlanCertError::UnsoundPlacementClaim`] fail-closed if ANY claimed
/// `RegionArena` value violates fresh-allocation origin, `@cryptosafe`/`Par*` isolation,
/// `ThetaBody` containment, or region-escape soundness.
pub fn verify_region_arena_placements(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &StaticMemoryPlan,
) -> Result<RegionArenaAuditReport, MemoryPlanCertError> {
    let nv = module.values.len();
    let mut claimed: Vec<(ValueId, RegionId)> = Vec::new();
    for idx in 0..nv {
        let vid = ValueId(idx as u32);
        if let StaticPlacement::RegionArena { enclosing_region } = plan.placement(vid) {
            claimed.push((vid, enclosing_region));
        }
    }
    if claimed.is_empty() {
        return Ok(RegionArenaAuditReport::default());
    }
    let ridx = VerifyRegionIndex::build(module);
    let is_rc: Vec<bool> = (0..nv)
        .map(|i| {
            u32::try_from(i)
                .is_ok_and(|r| module.edge_fact(ValueId(r)).is_some_and(EdgeFact::needs_rc))
        })
        .collect();
    let flow = VerifyFlowGraph::build(module, rc_plan, &ridx, &is_rc);
    let (mut comp_of, mut summaries, mut queue) = (vec![0u32; nv], Vec::new(), Vec::new());
    let (mut regions_seen, mut verified_arena_regions) =
        (BitSet::with_capacity(module.regions.len()), 0);
    for &(vid, enc) in &claimed {
        let pl = StaticPlacement::RegionArena {
            enclosing_region: enc,
        };
        if !is_rc[vid.index()]
            || !is_arena_fresh_alloc(module, vid)
            || enc.index() >= module.regions.len()
            || ridx.in_crypto[enc.index()]
            || ridx.in_par[enc.index()]
        {
            return Err(reject_placement(vid, pl));
        }
        let cid = if comp_of[vid.index()] == 0 {
            let next_id = (summaries.len() + 1) as u32;
            let sum = analyze_component_bfs(
                vid.index(),
                next_id,
                module,
                &ridx,
                &flow,
                &mut comp_of,
                &mut queue,
            );
            summaries.push(sum);
            next_id
        } else {
            comp_of[vid.index()]
        };
        let sum = summaries[(cid - 1) as usize];
        let enc_depth = ridx.depth[enc.index()];
        if sum.escaped
            || !ridx.is_ancestor(enc, sum.shallowest_reg)
            || sum.max_theta_depth > enc_depth
            || enc_depth >= sum.min_result_depth
        {
            return Err(reject_placement(vid, pl));
        }
        if !regions_seen.contains(enc.index()) {
            regions_seen.insert(enc.index());
            verified_arena_regions += 1;
        }
    }
    Ok(RegionArenaAuditReport {
        verified_arena_values: claimed.len(),
        verified_arena_regions,
    })
}

fn has_valid_stack_local_origin(module: &ZirModule, enc: RegionId, mut vid: ValueId) -> bool {
    for _ in 0..16 {
        let Some(vdef) = module.values.get(vid) else {
            return false;
        };
        if vdef.region != enc {
            return false;
        }
        let ValueOrigin::NodeOutput { node, index } = vdef.origin else {
            return false;
        };
        let Some(n) = module.nodes.get(node) else {
            return false;
        };
        let ins = module.node_inputs(node).unwrap_or(&[]);
        let outs = module.node_outputs(node).unwrap_or(&[]);
        if matches!(n.kind, NodeKind::Theta { .. }) {
            let Some(&init_v) = ins.get(index as usize) else {
                return false;
            };
            vid = init_v;
            continue;
        }
        return index == 0 && is_stack_local_eligible_node(module, n.kind, ins, outs);
    }
    false
}

struct StackAuditCtx<'a> {
    module: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
    plan: &'a StaticMemoryPlan,
    ridx: &'a VerifyRegionIndex,
    target_enc: &'a [Option<RegionId>],
}

impl StackAuditCtx<'_> {
    fn check_consume(&self, vid: ValueId, enc: RegionId, op_rid: RegionId) -> bool {
        let oi = op_rid.index();
        if oi >= self.ridx.in_crypto.len()
            || self.ridx.in_crypto[oi]
            || self.ridx.in_par[oi]
            || !self.ridx.is_ancestor(enc, op_rid)
        {
            return false;
        }
        if op_rid == enc {
            return true;
        }
        let crosses_theta = self.ridx.nearest_theta[oi]
            .is_some_and(|t| self.ridx.depth[t.index()] > self.ridx.depth[enc.index()]);
        !crosses_theta && allows_branch_drop_stack_local(self.module, vid)
    }
    fn scan_ops(
        &self,
        op_rid: RegionId,
        ops: &[RcOp],
        consumed: &mut [bool],
    ) -> Result<(), MemoryPlanCertError> {
        for &op in ops {
            match op {
                RcOp::Dup(v) | RcOp::Restitute { value: v, .. } => {
                    if let Some(Some(enc)) = self.target_enc.get(v.index()).copied() {
                        return Err(reject_stack(v, enc));
                    }
                }
                RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } => {
                    if let Some(Some(enc)) = self.target_enc.get(v.index()).copied() {
                        if !self.check_consume(v, enc, op_rid) {
                            return Err(reject_stack(v, enc));
                        }
                        consumed[v.index()] = true;
                    }
                }
                RcOp::TryReuse { from, target_node } => {
                    if let Some(Some(enc)) = self.target_enc.get(from.index()).copied() {
                        let pl = StaticPlacement::StackLocal {
                            enclosing_region: enc,
                        };
                        let target_ok = self
                            .module
                            .node_outputs(target_node)
                            .and_then(|o| o.first())
                            .is_some_and(|&ov| self.plan.placement(ov) == pl);
                        if !target_ok || !self.check_consume(from, enc, op_rid) {
                            return Err(reject_placement(from, pl));
                        }
                        consumed[from.index()] = true;
                    }
                }
                RcOp::DismantleTake { .. } => {}
            }
        }
        Ok(())
    }
    fn verify_node(
        &self,
        rid: RegionId,
        blocked: bool,
        nid: NodeId,
        consumed: &mut [bool],
    ) -> Result<(), MemoryPlanCertError> {
        let Some(node) = self.module.nodes.get(nid) else {
            return Ok(());
        };
        let ins = self.module.node_inputs(nid).unwrap_or(&[]);
        let outs = self.module.node_outputs(nid).unwrap_or(&[]);
        let nops = self.rc_plan.node(nid);
        if let Some(np) = nops {
            self.scan_ops(rid, &np.pre, consumed)?;
            self.scan_ops(rid, &np.post, consumed)?;
        }
        for (slot, &iv) in ins.iter().enumerate() {
            let Some(Some(enc)) = self.target_enc.get(iv.index()).copied() else {
                continue;
            };
            let mode = nops
                .and_then(|np| np.input_modes.get(slot).copied())
                .unwrap_or(OwnershipMode::Owned);
            let theta_fwd = matches!(node.kind, NodeKind::Theta { .. })
                && rid == enc
                && outs
                    .get(slot)
                    .is_some_and(|&ov| self.target_enc.get(ov.index()).copied() == Some(Some(enc)));
            if blocked
                || !self.ridx.is_ancestor(enc, rid)
                || (!theta_fwd
                    && (mode != OwnershipMode::Borrowed
                        || borrowed_slot_may_retain(self.module, node.kind, slot, ins, outs)))
            {
                return Err(reject_stack(iv, enc));
            }
        }
        Ok(())
    }
}

type ClaimedStackLocals = (Vec<Option<RegionId>>, Vec<(ValueId, RegionId)>);

fn collect_claimed_stack_locals(
    module: &ZirModule,
    plan: &StaticMemoryPlan,
    ridx: &VerifyRegionIndex,
) -> Result<ClaimedStackLocals, MemoryPlanCertError> {
    let mut target_enc: Vec<Option<RegionId>> = vec![None; module.values.len()];
    let mut claimed: Vec<(ValueId, RegionId)> = Vec::new();
    for (idx, slot) in target_enc.iter_mut().enumerate() {
        let vid = ValueId(idx as u32);
        if let StaticPlacement::StackLocal { enclosing_region } = plan.placement(vid) {
            let needs_rc = module.edge_fact(vid).is_some_and(EdgeFact::needs_rc);
            if !needs_rc
                || enclosing_region.index() >= module.regions.len()
                || ridx.in_crypto[enclosing_region.index()]
                || ridx.in_par[enclosing_region.index()]
                || !has_valid_stack_local_origin(module, enclosing_region, vid)
            {
                return Err(reject_stack(vid, enclosing_region));
            }
            *slot = Some(enclosing_region);
            claimed.push((vid, enclosing_region));
        }
    }
    Ok((target_enc, claimed))
}

/// Independently verifies every [`StaticPlacement::StackLocal`] claim in `plan` in `O(V + E)` time.
pub(crate) fn verify_stack_local_placements(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &StaticMemoryPlan,
) -> Result<usize, MemoryPlanCertError> {
    let ridx = VerifyRegionIndex::build(module);
    let (target_enc, claimed) = collect_claimed_stack_locals(module, plan, &ridx)?;
    if claimed.is_empty() {
        return Ok(0);
    }
    let ctx = StackAuditCtx {
        module,
        rc_plan,
        plan,
        ridx: &ridx,
        target_enc: &target_enc,
    };
    let mut consumed = vec![false; module.values.len()];
    for (rid, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            if let Some(Some(enc)) = target_enc.get(rv.index()).copied() {
                return Err(reject_stack(rv, enc));
            }
        }
        if let Some(rp) = rc_plan.region(rid) {
            ctx.scan_ops(rid, &rp.entry_ops, &mut consumed)?;
            ctx.scan_ops(rid, &rp.exit_ops, &mut consumed)?;
        }
        let ri = rid.index();
        let blocked = ri >= ridx.in_crypto.len() || ridx.in_crypto[ri] || ridx.in_par[ri];
        for &nid in &reg.nodes {
            ctx.verify_node(rid, blocked, nid, &mut consumed)?;
        }
    }
    for &(vid, enc) in &claimed {
        if !consumed[vid.index()] {
            return Err(reject_stack(vid, enc));
        }
    }
    Ok(claimed.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_zir::ir::{ConstVal as CV, PrimOp as P, RegionKind as RK};
    use zed_zir::{ModuleBuilder, ParamSpec as PS, ZirType as T, plan_module_rc};

    fn ok<V, E>(r: Result<V, E>) -> V {
        match r {
            Ok(v) => v,
            Err(_) => unreachable!(),
        }
    }

    #[test]
    fn stack_and_arena_verifiers_cover_edges() {
        let (sp, mut it) = (zed_span::Span::synthetic(), zed_intern::Interner::new());
        let (ef, fx) = (EdgeFact::typed, it.intern("x"));
        let (if_, bf, byf) = (ef(T::Int), ef(T::Bool), ef(T::Bytes));
        let rf = ef(T::Record(vec![(fx, T::Int)]));
        let mut mb = ModuleBuilder::new();
        let (fid, r0, _) =
            ok(mb.begin_function(it.intern("va"), &[PS::new(byf.clone())], true, sp));
        mb.set_entry(fid);
        let lp = ok(mb.emit_load_param(r0, 0, byf.clone(), sp)).1;
        let c0 = ok(mb.emit_const(r0, CV::Int(zed_num::Int::from(0)), if_.clone(), sp)).1;
        let kf = ok(mb.emit_const(r0, CV::Bool(false), bf, sp)).1;
        let kx = ok(mb.emit_const(r0, CV::Atom(fx), ef(T::Atom(Some(fx))), sp)).1;
        let b0 = ok(mb.emit_prim(r0, P::BytesMake, &[c0], byf.clone(), sp)).1;
        let tb = ok(mb.create_region(RK::ThetaBody, &[PS::new(byf.clone())])).0;
        let bn = ok(mb.emit_prim(tb, P::BytesMake, &[c0], byf.clone(), sp)).1;
        ok(mb.set_region_results(tb, &[kf, bn]));
        let to = ok(mb.emit_theta(r0, tb, &[b0], std::slice::from_ref(&byf), sp)).1;
        let hl = ok(mb.emit_prim(r0, P::BoxAllocZeroed, &[c0, c0], rf.clone(), sp)).1;
        let rec = ok(mb.emit_prim(r0, P::RecordMake, &[kx, c0], rf, sp)).1;
        let _ = ok(mb.emit_prim(r0, P::WriteHoleSlot, &[hl, c0, rec], if_.clone(), sp));
        let l0 = ok(mb.emit_prim(r0, P::BytesLen, &[to[0]], if_, sp)).1;
        let _ = ok(mb.emit_return(r0, &[l0], sp));
        ok(mb.set_region_results(r0, &[l0]));
        let m = mb.finish();
        let mut rc = ok(plan_module_rc(&m));
        let mut plan = ok(zed_zir::memory_plan::plan_static_memory(&m, &rc));
        let _ = zed_zir::memory_plan_arena::plan_region_arenas(&m, &rc, &mut plan);
        assert!(verify_region_arena_placements(&m, &rc, &plan).is_ok());
        assert!(verify_stack_local_placements(&m, &rc, &plan).is_ok());
        let sl = |enclosing_region| StaticPlacement::StackLocal { enclosing_region };
        let mut p1 = plan.clone();
        p1.value_placement.insert(b0, sl(r0));
        assert!(verify_stack_local_placements(&m, &rc, &p1).is_err());
        p1.value_placement.insert(to[0], sl(tb));
        assert!(verify_stack_local_placements(&m, &rc, &p1).is_err());
        let tn = match m.nodes.iter_enumerated().next() {
            Some((n, _)) => n,
            None => unreachable!(),
        };
        let mut rc_d = rc.clone();
        if let Some(tr) = rc_d.regions.get_mut(tb) {
            tr.exit_ops.push(RcOp::Drop(to[0]));
        }
        assert!(verify_stack_local_placements(&m, &rc_d, &plan).is_err());
        if let Some(r) = rc.regions.get_mut(r0) {
            r.exit_ops.push(RcOp::Restitute {
                value: lp,
                source_node: tn,
                tag: fx,
            });
            r.entry_ops.push(RcOp::TryReuse {
                from: to[0],
                target_node: tn,
            });
        }
        plan.value_placement.insert(
            hl,
            StaticPlacement::RegionArena {
                enclosing_region: r0,
            },
        );
        let _ = verify_region_arena_placements(&m, &rc, &plan);
        assert!(verify_stack_local_placements(&m, &rc, &plan).is_err());
        assert!(!has_valid_stack_local_origin(&m, r0, ValueId(9999)));
    }
}
