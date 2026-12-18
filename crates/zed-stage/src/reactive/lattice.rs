//! Strictly iterative `O(V + E)` variability stratum lattice propagation and
//! taint/impurity tracking over canonical RVSDG [`zed_zir::ZirModule`].

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_ds::Id;
use zed_zir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId, ZirModule, validate_module};

use super::cost::{
    compute_downstream_costs, compute_region_meta, compute_region_topo_orders,
    estimate_node_eval_cost,
};
use super::model::{ChangeStratum, ReactivePlanError, WaveRootSpec};
use super::seed::{
    ValueState, build_value_consumers, collect_child_regions, propagate_direct_apply,
    seed_initial_facts, validate_root_spec,
};

/// Derived structural, stratum, taint, and downstream-cost tables for a [`ZirModule`].
pub(super) struct LatticeAnalysis {
    pub(super) region_loop_depth: Vec<u16>,
    pub(super) region_in_cond: Vec<bool>,
    pub(super) region_enclosing_theta: Vec<Option<NodeId>>,
    pub(super) region_parent: Vec<Option<RegionId>>,
    pub(super) node_strata: Vec<ChangeStratum>,
    pub(super) value_strata: Vec<ChangeStratum>,
    pub(super) node_secret: Vec<bool>,
    pub(super) node_untrusted: Vec<bool>,
    pub(super) node_impure: Vec<bool>,
    pub(super) node_costs: Vec<u64>,
    pub(super) downstream_costs: Vec<u64>,
}

/// Per-region control-dependence stratum/taint floor and node worklist state.
struct RegionWorklist {
    ctrl_strata: Vec<ChangeStratum>,
    ctrl_secret: Vec<bool>,
    ctrl_untrusted: Vec<bool>,
    in_queue: Vec<bool>,
    queue: VecDeque<NodeId>,
}

impl RegionWorklist {
    fn new(n_len: usize, r_len: usize) -> Self {
        Self {
            ctrl_strata: vec![ChangeStratum::Static; r_len],
            ctrl_secret: vec![false; r_len],
            ctrl_untrusted: vec![false; r_len],
            in_queue: vec![true; n_len],
            queue: (0..n_len).map(|i| NodeId(i as u32)).collect(),
        }
    }

    fn enqueue(&mut self, nid: NodeId) {
        if !self.in_queue[nid.index()] {
            self.in_queue[nid.index()] = true;
            self.queue.push_back(nid);
        }
    }

    fn bump_region(
        &mut self,
        module: &ZirModule,
        rid: RegionId,
        s: ChangeStratum,
        sec: bool,
        unt: bool,
    ) {
        let ri = rid.index();
        let ns = if sec {
            ChangeStratum::HotTransient
        } else {
            self.ctrl_strata[ri].join(s)
        };
        let nsec = self.ctrl_secret[ri] | sec;
        let nunt = self.ctrl_untrusted[ri] | unt;
        if ns != self.ctrl_strata[ri]
            || nsec != self.ctrl_secret[ri]
            || nunt != self.ctrl_untrusted[ri]
        {
            self.ctrl_strata[ri] = ns;
            self.ctrl_secret[ri] = nsec;
            self.ctrl_untrusted[ri] = nunt;
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    self.enqueue(nid);
                }
            }
        }
    }
}

/// Validates `module` and `spec`, then runs iterative `O(V + E)` stratum & taint propagation.
pub(super) fn analyze_lattice(
    module: &ZirModule,
    spec: &WaveRootSpec,
) -> Result<LatticeAnalysis, ReactivePlanError> {
    validate_module(module)?;
    validate_root_spec(module, spec)?;

    let n_len = module.nodes.len();
    let v_len = module.values.len();
    let meta = compute_region_meta(module);
    let region_topo_orders = compute_region_topo_orders(module);

    let mut vals = ValueState {
        strata: vec![ChangeStratum::Static; v_len],
        secret: vec![spec.in_cryptosafe; v_len],
        untrusted: vec![false; v_len],
    };
    let mut node_strata = vec![ChangeStratum::Static; n_len];
    let mut node_secret = vec![spec.in_cryptosafe; n_len];
    let mut node_untrusted = vec![false; n_len];
    let mut node_impure = vec![false; n_len];

    seed_initial_facts(
        module,
        spec,
        &meta.loop_depth,
        &meta.in_crypto,
        &mut vals,
        &mut node_strata,
        &mut node_secret,
        &mut node_untrusted,
        &mut node_impure,
    );

    let value_consumers = build_value_consumers(module);
    propagate_monotone(
        module,
        &value_consumers,
        &mut vals,
        &mut node_strata,
        &mut node_secret,
        &mut node_untrusted,
        &node_impure,
    );

    let mut node_costs = vec![0u64; n_len];
    for (nid, _) in module.nodes.iter_enumerated() {
        node_costs[nid.index()] = estimate_node_eval_cost(module, nid, spec);
    }
    let downstream_costs = compute_downstream_costs(module, &region_topo_orders, &node_costs);

    Ok(LatticeAnalysis {
        region_loop_depth: meta.loop_depth,
        region_in_cond: meta.in_cond,
        region_enclosing_theta: meta.enclosing_theta,
        region_parent: meta.parent_region,
        node_strata,
        value_strata: vals.strata,
        node_secret,
        node_untrusted,
        node_impure,
        node_costs,
        downstream_costs,
    })
}

fn propagate_monotone(
    module: &ZirModule,
    value_consumers: &[Vec<NodeId>],
    vals: &mut ValueState,
    node_strata: &mut [ChangeStratum],
    node_secret: &mut [bool],
    node_untrusted: &mut [bool],
    node_impure: &[bool],
) {
    let mut wl = RegionWorklist::new(module.nodes.len(), module.regions.len());

    while let Some(nid) = wl.queue.pop_front() {
        let idx = nid.index();
        wl.in_queue[idx] = false;
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let ri = node.region.index();
        let ctrl_s = wl.ctrl_strata[ri];
        let mut s = node_strata[idx].join(ctrl_s);
        let mut sec = node_secret[idx] | wl.ctrl_secret[ri];
        let mut unt = node_untrusted[idx] | wl.ctrl_untrusted[ri];

        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            s = s.join(vals.strata[inp.index()]);
            sec |= vals.secret[inp.index()];
            unt |= vals.untrusted[inp.index()];
        }
        if let NodeKind::LoadParam { index } = node.kind
            && let Some(reg) = module.regions.get(node.region)
            && let Some(&pvid) = reg.params.get(index as usize)
        {
            s = s.join(vals.strata[pvid.index()]);
            sec |= vals.secret[pvid.index()];
            unt |= vals.untrusted[pvid.index()];
        }
        if sec || node_impure[idx] {
            s = ChangeStratum::HotTransient;
        }
        node_strata[idx] = s;
        node_secret[idx] = sec;
        node_untrusted[idx] = unt;

        let mut changed_vals = Vec::new();
        propagate_node_outputs(
            module,
            nid,
            node.kind,
            ctrl_s,
            s,
            sec,
            unt,
            vals,
            &mut wl,
            &mut changed_vals,
        );
        for vid in changed_vals {
            for &dst in &value_consumers[vid.index()] {
                wl.enqueue(dst);
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches monotone stratum and taint updates from one RVSDG node to outputs and child regions"
)]
fn propagate_node_outputs(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    ctrl_s: ChangeStratum,
    node_s: ChangeStratum,
    node_sec: bool,
    node_unt: bool,
    vals: &mut ValueState,
    wl: &mut RegionWorklist,
    changed: &mut Vec<ValueId>,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    match kind {
        NodeKind::Theta { body } => {
            propagate_theta(
                module, body, inputs, outputs, ctrl_s, node_sec, node_unt, vals, wl, changed,
            );
        }
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            propagate_gamma(
                module, brs, inputs, outputs, ctrl_s, node_sec, node_unt, vals, wl, changed,
            );
        }
        NodeKind::Lambda { body, .. } => {
            propagate_lambda(
                module, body, outputs, node_s, node_sec, node_unt, vals, wl, changed,
            );
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            propagate_direct_apply(
                module, callee, inputs, outputs, node_s, node_sec, node_unt, vals, changed,
            );
        }
        NodeKind::ElseHandle { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. } => {
            propagate_structured(
                module, kind, outputs, ctrl_s, node_s, node_sec, node_unt, vals, wl, changed,
            );
        }
        _ => {
            for &ov in outputs {
                vals.bump(ov, node_s, node_sec, node_unt, changed);
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates Theta entry/back-edge parameters, secret predicate control context, and loop results"
)]
fn propagate_theta(
    module: &ZirModule,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    ctrl_s: ChangeStratum,
    node_sec: bool,
    node_unt: bool,
    vals: &mut ValueState,
    wl: &mut RegionWorklist,
    changed: &mut Vec<ValueId>,
) {
    let Some(breg) = module.regions.get(body) else {
        return;
    };
    let pred_s = breg
        .results
        .first()
        .map_or(ChangeStratum::Static, |v| vals.strata[v.index()]);
    let pred_sec = breg.results.first().is_some_and(|v| vals.secret[v.index()]) | node_sec;
    let pred_unt = breg
        .results
        .first()
        .is_some_and(|v| vals.untrusted[v.index()])
        | node_unt;
    wl.bump_region(module, body, ctrl_s, pred_sec, pred_unt);
    for (slot, &pvid) in breg.params.iter().enumerate() {
        if let Some(&iv) = inputs.get(slot) {
            vals.bump(
                pvid,
                vals.strata[iv.index()],
                vals.secret[iv.index()] | pred_sec,
                vals.untrusted[iv.index()] | pred_unt,
                changed,
            );
        }
        if let Some(&rv) = breg.results.get(slot + 1) {
            vals.bump(
                pvid,
                vals.strata[rv.index()],
                vals.secret[rv.index()] | pred_sec,
                vals.untrusted[rv.index()] | pred_unt,
                changed,
            );
            if let Some(&ov) = outputs.get(slot) {
                vals.bump(
                    ov,
                    vals.strata[rv.index()].join(pred_s),
                    vals.secret[rv.index()] | pred_sec,
                    vals.untrusted[rv.index()] | pred_unt,
                    changed,
                );
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates Gamma selector control dependence, branch inputs, and branch results"
)]
fn propagate_gamma(
    module: &ZirModule,
    branches: &[RegionId],
    inputs: &[ValueId],
    outputs: &[ValueId],
    ctrl_s: ChangeStratum,
    node_sec: bool,
    node_unt: bool,
    vals: &mut ValueState,
    wl: &mut RegionWorklist,
    changed: &mut Vec<ValueId>,
) {
    let sel_s = inputs
        .first()
        .map_or(ChangeStratum::Static, |v| vals.strata[v.index()])
        .join(ctrl_s);
    let sel_sec = inputs.first().is_some_and(|v| vals.secret[v.index()]) | node_sec;
    let sel_unt = inputs.first().is_some_and(|v| vals.untrusted[v.index()]) | node_unt;
    for &br in branches {
        wl.bump_region(module, br, sel_s, sel_sec, sel_unt);
        let Some(breg) = module.regions.get(br) else {
            continue;
        };
        for (slot, &pvid) in breg.params.iter().enumerate() {
            let (is, isec, iunt) =
                inputs
                    .get(slot + 1)
                    .map_or((ChangeStratum::Static, false, false), |iv| {
                        (
                            vals.strata[iv.index()],
                            vals.secret[iv.index()],
                            vals.untrusted[iv.index()],
                        )
                    });
            vals.bump(
                pvid,
                is.join(sel_s),
                isec | sel_sec,
                iunt | sel_unt,
                changed,
            );
        }
        for (slot, &rv) in breg.results.iter().enumerate() {
            if let Some(&ov) = outputs.get(slot) {
                vals.bump(
                    ov,
                    vals.strata[rv.index()].join(sel_s),
                    vals.secret[rv.index()] | sel_sec,
                    vals.untrusted[rv.index()] | sel_unt,
                    changed,
                );
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates Lambda closure parameter InitOnce floor and enclosing secret/untrusted context"
)]
fn propagate_lambda(
    module: &ZirModule,
    body: RegionId,
    outputs: &[ValueId],
    node_s: ChangeStratum,
    node_sec: bool,
    node_unt: bool,
    vals: &mut ValueState,
    wl: &mut RegionWorklist,
    changed: &mut Vec<ValueId>,
) {
    wl.bump_region(module, body, ChangeStratum::Static, node_sec, node_unt);
    if let Some(breg) = module.regions.get(body) {
        let param_s = node_s.join(ChangeStratum::InitOnce);
        for &pvid in &breg.params {
            vals.bump(pvid, param_s, node_sec, node_unt, changed);
        }
    }
    for &ov in outputs {
        vals.bump(ov, node_s, node_sec, node_unt, changed);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates structured multi-region child control context and results into outer outputs"
)]
fn propagate_structured(
    module: &ZirModule,
    kind: NodeKind,
    outputs: &[ValueId],
    ctrl_s: ChangeStratum,
    node_s: ChangeStratum,
    node_sec: bool,
    node_unt: bool,
    vals: &mut ValueState,
    wl: &mut RegionWorklist,
    changed: &mut Vec<ValueId>,
) {
    let mut joined_s = node_s;
    let mut joined_sec = node_sec;
    let mut joined_unt = node_unt;
    for crid in collect_child_regions(module, kind) {
        wl.bump_region(module, crid, ctrl_s, node_sec, node_unt);
        if let Some(creg) = module.regions.get(crid) {
            for &pvid in &creg.params {
                vals.bump(pvid, node_s, node_sec, node_unt, changed);
            }
            for &rvid in &creg.results {
                joined_s = joined_s.join(vals.strata[rvid.index()]);
                joined_sec |= vals.secret[rvid.index()];
                joined_unt |= vals.untrusted[rvid.index()];
            }
        }
    }
    for &ov in outputs {
        vals.bump(ov, joined_s, joined_sec, joined_unt, changed);
    }
}
