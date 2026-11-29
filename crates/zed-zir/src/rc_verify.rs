//! Static Perceus RC balance and ownership-conservation verifier (`O(V + E)`).
//!
//! Mathematically verifies that a [`ModuleRcPlan`] conserves ownership on every
//! region and every path of a [`ZirModule`]:
//! - Zero memory leaks (`owned == 0` for every value on region exit),
//! - Zero double-frees and zero drops of borrowed values,
//! - Zero use-after-drops (including alias-safe ordering where owned inputs of
//!   a call are consumed before checking simultaneous borrowed inputs),
//! - Exact `LoadParam` ownership transfer,
//! - Mechanical rejection of uncaptured outer references in `Lambda` bodies,
//! - Exact topological validity of every region's `node_order`,
//! - Zero RC ops on unboxed scalar values,
//! - Exact calling-convention agreement across `Apply`, `Gamma`, `Theta`,
//!   `ElseHandle`, `Lambda`, `PortCall`, and `Prim`, and
//! - Sound [`RcOp::TryReuse`] targeting, non-aliasing, and layout compatibility.

use zed_ds::{DenseMap, Id};

use crate::error::ZirError;
use crate::ir::{NodeId, NodeKind, Region, RegionId, ValueId, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::rc_liveness::{
    ModuleLiveness, analyze_liveness, collect_child_regions, for_each_local_producer,
};
use crate::rc_model::{ModuleRcPlan, NodeRcOps, RcPlanError, RegionRcPlan};
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::{RcOp, ReuseLayout, infer_value_layouts};
use crate::rc_verify_modes::{check_rc_target, validate_reuse_op, verify_cross_region_modes};
use crate::validate::validate_module;

/// Rejects any `NodeKind::Lambda` whose body (or nested child region) directly
/// references an outer value rather than capturing it explicitly in `Lambda.inputs`.
pub(crate) fn check_no_uncaptured_lambda_refs(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> Result<(), RcPlanError> {
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Lambda { body, .. } = node.kind
            && let Some(&value) = liveness.region(body).and_then(|r| r.outer_live_in.first())
        {
            return Err(RcPlanError::UncapturedLambdaOuterRef {
                region: body,
                node: nid,
                value,
            });
        }
    }
    Ok(())
}

/// Verifies ownership conservation, mode agreement, scalar elision, schedule
/// topology, and reuse soundness for `plan` against `module` in `O(V + E + |RcOps|)`.
pub fn verify_rc_balance(module: &ZirModule, plan: &ModuleRcPlan) -> Result<(), RcPlanError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    check_no_uncaptured_lambda_refs(module, &liveness)?;
    let layouts = infer_value_layouts(module, &liveness);
    let mut state = VerifyState::new(module.values.len());
    let mut child_buf: Vec<RegionId> = Vec::new();
    let mut pos_of = vec![u32::MAX; module.nodes.len()];

    for &rid in &liveness.region_postorder {
        verify_region(
            module,
            plan,
            rid,
            &liveness,
            &layouts,
            &mut state,
            &mut child_buf,
            &mut pos_of,
        )?;
    }
    verify_cross_region_modes(module, plan)
}

struct VerifyState {
    borrowed: Vec<bool>,
    owned: Vec<u32>,
    touched: Vec<ValueId>,
}

impl VerifyState {
    fn new(v_count: usize) -> Self {
        Self {
            borrowed: vec![false; v_count],
            owned: vec![0u32; v_count],
            touched: Vec::new(),
        }
    }

    fn touch(&mut self, vid: ValueId) {
        let idx = vid.index();
        if !self.borrowed[idx] && self.owned[idx] == 0 {
            self.touched.push(vid);
        }
    }

    fn set_borrowed(&mut self, vid: ValueId) {
        self.touch(vid);
        self.borrowed[vid.index()] = true;
    }

    fn give_owned(&mut self, vid: ValueId) {
        self.touch(vid);
        self.owned[vid.index()] = self.owned[vid.index()].saturating_add(1);
    }

    fn reset(&mut self) {
        for v in self.touched.drain(..) {
            self.borrowed[v.index()] = false;
            self.owned[v.index()] = 0;
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "region verifier shares liveness, layout table, and reusable state buffers for O(V + E)"
)]
fn verify_region(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    rid: RegionId,
    liveness: &ModuleLiveness,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
    pos_of: &mut [u32],
) -> Result<(), RcPlanError> {
    let region = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })?;
    let rplan = plan
        .region(rid)
        .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
    if rplan.param_modes.len() != region.params.len() {
        return Err(RcPlanError::MissingRegionPlan { region: rid });
    }
    verify_node_schedule(module, region, rplan, rid, liveness, pos_of, child_buf)?;

    let reg_live = liveness
        .region(rid)
        .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
    for (idx, &param) in region.params.iter().enumerate() {
        if value_needs_rc(module, param) {
            match rplan.param_modes[idx] {
                OwnershipMode::Owned => st.give_owned(param),
                OwnershipMode::Borrowed => st.set_borrowed(param),
            }
        }
    }
    for &ov in &reg_live.outer_live_in {
        if value_needs_rc(module, ov) {
            st.set_borrowed(ov);
        }
    }

    apply_ops(module, rid, None, false, &rplan.entry_ops, layouts, st)?;
    for &nid in &rplan.node_order {
        let nops = plan
            .node(nid)
            .ok_or(RcPlanError::MissingNodePlan { node: nid })?;
        verify_node_step(module, rid, nid, nops, liveness, layouts, st, child_buf)?;
    }
    apply_ops(module, rid, None, false, &rplan.exit_ops, layouts, st)?;

    verify_region_exit(module, rid, &region.results, st)
}

fn verify_region_exit(
    module: &ZirModule,
    rid: RegionId,
    results: &[ValueId],
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    for (slot, &res) in results.iter().enumerate() {
        if !value_needs_rc(module, res) {
            continue;
        }
        if st.owned[res.index()] == 0 {
            st.reset();
            return Err(RcPlanError::ReturnUnownedValue {
                region: rid,
                value: res,
                result_slot: slot,
            });
        }
        st.owned[res.index()] -= 1;
    }
    for &vid in &st.touched {
        let rem = st.owned[vid.index()];
        if rem > 0 {
            st.reset();
            return Err(RcPlanError::LeakedValue {
                region: rid,
                value: vid,
                remaining_copies: rem,
            });
        }
    }
    st.reset();
    Ok(())
}

fn verify_node_schedule(
    module: &ZirModule,
    region: &Region,
    rplan: &RegionRcPlan,
    rid: RegionId,
    liveness: &ModuleLiveness,
    pos_of: &mut [u32],
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    for (pos, &nid) in rplan.node_order.iter().enumerate() {
        let idx = nid.index();
        if idx >= pos_of.len() || pos_of[idx] != u32::MAX {
            clear_pos(pos_of, &rplan.node_order);
            return Err(RcPlanError::NodeOrderMismatch {
                region: rid,
                node: nid,
            });
        }
        pos_of[idx] = u32::try_from(pos).unwrap_or(u32::MAX);
    }
    for &nid in &region.nodes {
        if pos_of[nid.index()] == u32::MAX {
            clear_pos(pos_of, &rplan.node_order);
            return Err(RcPlanError::NodeOrderMismatch {
                region: rid,
                node: nid,
            });
        }
    }
    if rplan.node_order.len() != region.nodes.len() {
        let extra = rplan.node_order.first().copied().unwrap_or(NodeId(0));
        clear_pos(pos_of, &rplan.node_order);
        return Err(RcPlanError::NodeOrderMismatch {
            region: rid,
            node: extra,
        });
    }
    for (u_pos, &nid) in rplan.node_order.iter().enumerate() {
        let mut bad_order = false;
        for_each_local_producer(module, rid, nid, &liveness.regions, child_buf, |def_nid| {
            if (pos_of[def_nid.index()] as usize) >= u_pos {
                bad_order = true;
            }
        })?;
        if bad_order {
            clear_pos(pos_of, &rplan.node_order);
            return Err(RcPlanError::NodeOrderMismatch {
                region: rid,
                node: nid,
            });
        }
    }
    clear_pos(pos_of, &rplan.node_order);
    Ok(())
}

fn clear_pos(pos_of: &mut [u32], nodes: &[NodeId]) {
    for &nid in nodes {
        if let Some(slot) = pos_of.get_mut(nid.index()) {
            *slot = u32::MAX;
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "node step verifier checks pre-ops, inputs, outputs, and post-ops"
)]
fn verify_node_step(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    nops: &NodeRcOps,
    liveness: &ModuleLiveness,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    apply_ops(module, rid, Some(nid), true, &nops.pre, layouts, st)?;
    verify_node_inputs(module, rid, nid, node.kind, nops, liveness, st, child_buf)?;
    for &out in module.node_outputs(nid).unwrap_or(&[]) {
        if value_needs_rc(module, out) {
            st.give_owned(out);
        }
    }
    apply_ops(module, rid, Some(nid), false, &nops.post, layouts, st)
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies owned/borrowed operands, LoadParam ownership transfer, and child outer borrows"
)]
fn verify_node_inputs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    nops: &NodeRcOps,
    liveness: &ModuleLiveness,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    if nops.input_modes.len() != inputs.len() {
        return Err(RcPlanError::MissingNodePlan { node: nid });
    }
    // Consume all Owned inputs first so simultaneous Borrowed inputs of the
    // same value cannot silently alias a dying reference (Perceus Sec. 2.4).
    for (slot, &inp) in inputs.iter().enumerate() {
        if value_needs_rc(module, inp) && nops.input_modes[slot] == OwnershipMode::Owned {
            if st.owned[inp.index()] == 0 {
                return Err(RcPlanError::OwnedUseWithoutOwnership {
                    region: rid,
                    node: nid,
                    slot,
                    value: inp,
                });
            }
            st.owned[inp.index()] -= 1;
        }
    }
    for (slot, &inp) in inputs.iter().enumerate() {
        if value_needs_rc(module, inp)
            && nops.input_modes[slot] == OwnershipMode::Borrowed
            && !st.borrowed[inp.index()]
            && st.owned[inp.index()] == 0
        {
            return Err(RcPlanError::UseAfterDrop {
                region: rid,
                value: inp,
                node: Some(nid),
            });
        }
    }
    if let NodeKind::LoadParam { index } = kind
        && let Some(&param_vid) = module
            .regions
            .get(rid)
            .and_then(|r| r.params.get(index as usize))
        && value_needs_rc(module, param_vid)
    {
        if st.owned[param_vid.index()] == 0 {
            return Err(RcPlanError::OwnedUseWithoutOwnership {
                region: rid,
                node: nid,
                slot: index as usize,
                value: param_vid,
            });
        }
        st.owned[param_vid.index()] -= 1;
    }
    child_buf.clear();
    collect_child_regions(module, kind, child_buf)?;
    for &child in child_buf.iter() {
        if let Some(child_live) = liveness.region(child) {
            for &ov in &child_live.outer_live_in {
                if value_needs_rc(module, ov)
                    && !st.borrowed[ov.index()]
                    && st.owned[ov.index()] == 0
                {
                    return Err(RcPlanError::UseAfterDrop {
                        region: rid,
                        value: ov,
                        node: Some(nid),
                    });
                }
            }
        }
    }
    Ok(())
}

fn apply_ops(
    module: &ZirModule,
    rid: RegionId,
    current_node: Option<NodeId>,
    allow_reuse: bool,
    ops: &[RcOp],
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    let mut saw_reuse = false;
    for &op in ops {
        match op {
            RcOp::Dup(v) => {
                check_rc_target(module, rid, v, op)?;
                if !st.borrowed[v.index()] && st.owned[v.index()] == 0 {
                    return Err(RcPlanError::UseAfterDrop {
                        region: rid,
                        value: v,
                        node: current_node,
                    });
                }
                st.give_owned(v);
            }
            RcOp::Drop(v) => {
                check_rc_target(module, rid, v, op)?;
                if st.owned[v.index()] == 0 {
                    return Err(RcPlanError::DoubleFreeOrDropUnowned {
                        region: rid,
                        value: v,
                        node: current_node,
                    });
                }
                st.owned[v.index()] -= 1;
            }
            RcOp::TryReuse { from, target_node } => {
                check_rc_target(module, rid, from, op)?;
                if !allow_reuse {
                    return Err(RcPlanError::InvalidReuse {
                        region: rid,
                        node: target_node,
                        from,
                        reason: "TryReuse is only valid in pre_ops of its target_node",
                    });
                }
                validate_reuse_op(
                    module,
                    rid,
                    current_node,
                    from,
                    target_node,
                    saw_reuse,
                    layouts,
                )?;
                if st.owned[from.index()] == 0 {
                    return Err(RcPlanError::DoubleFreeOrDropUnowned {
                        region: rid,
                        value: from,
                        node: Some(target_node),
                    });
                }
                st.owned[from.index()] -= 1;
                saw_reuse = true;
            }
        }
    }
    Ok(())
}
