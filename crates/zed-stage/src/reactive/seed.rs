//! Root specification validation, initial stratum/taint/impurity seeding, and
//! value-consumer adjacency construction for [`super::lattice`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, Purity, RegionId, RegionKind, ValueId, ZirModule};

use super::model::{ChangeStratum, ReactivePlanError, WaveRootSpec};

/// Mutable SSA value lattice and taint arrays updated during monotone propagation.
pub(super) struct ValueState {
    pub(super) strata: Vec<ChangeStratum>,
    pub(super) secret: Vec<bool>,
    pub(super) untrusted: Vec<bool>,
}

impl ValueState {
    pub(super) fn bump(
        &mut self,
        vid: ValueId,
        s: ChangeStratum,
        sec: bool,
        unt: bool,
        out: &mut Vec<ValueId>,
    ) {
        let vi = vid.index();
        let ns = if sec {
            ChangeStratum::HotTransient
        } else {
            self.strata[vi].join(s)
        };
        let nsec = self.secret[vi] | sec;
        let nunt = self.untrusted[vi] | unt;
        if ns != self.strata[vi] || nsec != self.secret[vi] || nunt != self.untrusted[vi] {
            self.strata[vi] = ns;
            self.secret[vi] = nsec;
            self.untrusted[vi] = nunt;
            out.push(vid);
        }
    }
}

/// Validates every value and node ID referenced in `spec` against `module` bounds.
pub(super) fn validate_root_spec(
    module: &ZirModule,
    spec: &WaveRootSpec,
) -> Result<(), ReactivePlanError> {
    let v_len = module.values.len();
    let n_len = module.nodes.len();
    let check_v = |vid: ValueId| -> Result<(), ReactivePlanError> {
        if vid.index() >= v_len {
            Err(ReactivePlanError::InvalidRootId {
                kind: "value",
                id: vid.0,
                count: v_len,
            })
        } else {
            Ok(())
        }
    };
    let check_n = |nid: NodeId| -> Result<(), ReactivePlanError> {
        if nid.index() >= n_len {
            Err(ReactivePlanError::InvalidRootId {
                kind: "node",
                id: nid.0,
                count: n_len,
            })
        } else {
            Ok(())
        }
    };
    for &v in spec
        .init_once_values
        .iter()
        .chain(spec.wave_values.iter())
        .chain(spec.secret_values.iter())
        .chain(spec.untrusted_values.iter())
    {
        check_v(v)?;
    }
    for (&v, &depth) in &spec.loop_induction_values {
        check_v(v)?;
        if depth == 0 {
            return Err(ReactivePlanError::InvalidLoopDepth { value: v.0 });
        }
    }
    for &n in spec
        .secret_nodes
        .iter()
        .chain(spec.untrusted_nodes.iter())
        .chain(spec.impure_nodes.iter())
        .chain(spec.discharged_fallible_nodes.iter())
        .chain(spec.narrow_waist_nodes.iter())
        .chain(spec.loop_min_trips.keys())
        .chain(spec.finite_domain_cards.keys())
        .chain(spec.explicit_node_costs.keys())
    {
        check_n(n)?;
    }
    Ok(())
}

/// Seeds initial strata, `@cryptosafe`/`#secret`, `#untrusted`, and impurity facts.
#[expect(
    clippy::too_many_arguments,
    reason = "initializes value and node stratum/taint/impurity seed arrays before worklist propagation"
)]
pub(super) fn seed_initial_facts(
    module: &ZirModule,
    spec: &WaveRootSpec,
    region_loop_depth: &[u16],
    region_in_crypto: &[bool],
    vals: &mut ValueState,
    node_strata: &mut [ChangeStratum],
    node_secret: &mut [bool],
    node_untrusted: &mut [bool],
    node_impure: &mut [bool],
) {
    for (_, reg) in module.regions.iter_enumerated() {
        if matches!(reg.kind, RegionKind::Function | RegionKind::Lambda) {
            for &p in &reg.params {
                vals.strata[p.index()] = vals.strata[p.index()].join(ChangeStratum::InitOnce);
            }
        }
    }
    for &v in &spec.init_once_values {
        vals.strata[v.index()] = vals.strata[v.index()].join(ChangeStratum::InitOnce);
    }
    for (&v, &d) in &spec.loop_induction_values {
        vals.strata[v.index()] = vals.strata[v.index()].join(ChangeStratum::LoopInvariant(d));
    }
    for &v in &spec.wave_values {
        vals.strata[v.index()] =
            vals.strata[v.index()].join(ChangeStratum::WaveReactive(spec.wave_depth));
    }
    for &v in &spec.secret_values {
        vals.secret[v.index()] = true;
        vals.strata[v.index()] = ChangeStratum::HotTransient;
    }
    for &v in &spec.untrusted_values {
        vals.untrusted[v.index()] = true;
    }

    for (nid, node) in module.nodes.iter_enumerated() {
        let idx = nid.index();
        let is_port = matches!(node.kind, NodeKind::PortCall { .. });
        let out_impure = module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
            module
                .edge_fact(v)
                .is_some_and(|f| f.purity != Purity::Pure)
        });
        if is_port || out_impure || spec.impure_nodes.contains(&nid) {
            node_impure[idx] = true;
            node_strata[idx] = ChangeStratum::HotTransient;
        }
        if spec.secret_nodes.contains(&nid) || region_in_crypto[node.region.index()] {
            node_secret[idx] = true;
            node_strata[idx] = ChangeStratum::HotTransient;
        }
        if spec.untrusted_nodes.contains(&nid) {
            node_untrusted[idx] = true;
        }
        if let NodeKind::Theta { body } = node.kind
            && let Some(breg) = module.regions.get(body)
        {
            let depth = region_loop_depth[body.index()].max(1);
            for (slot, &pvid) in breg.params.iter().enumerate() {
                if breg.results.get(slot + 1).copied() != Some(pvid) {
                    vals.strata[pvid.index()] =
                        vals.strata[pvid.index()].join(ChangeStratum::LoopInvariant(depth));
                }
            }
        }
    }
}

/// Builds reverse adjacency from every `ValueId` to the RVSDG nodes reading it.
pub(super) fn build_value_consumers(module: &ZirModule) -> Vec<Vec<NodeId>> {
    let mut consumers = vec![Vec::new(); module.values.len()];
    for (nid, node) in module.nodes.iter_enumerated() {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            consumers[inp.index()].push(nid);
        }
        if let NodeKind::LoadParam { index } = node.kind
            && let Some(reg) = module.regions.get(node.region)
            && let Some(&pvid) = reg.params.get(index as usize)
        {
            consumers[pvid.index()].push(nid);
        }
        for crid in collect_child_regions(module, node.kind) {
            if let Some(creg) = module.regions.get(crid) {
                for &rvid in &creg.results {
                    consumers[rvid.index()].push(nid);
                }
            }
        }
    }
    consumers
}

/// Returns all directly owned child regions of a structured RVSDG node.
pub(super) fn collect_child_regions(module: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    let mut regions = Vec::new();
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => regions.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            regions.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            regions.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                regions.push(arm.handler);
            }
            regions.extend(default_arm);
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
    regions
}
