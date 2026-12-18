//! Root specification validation, initial stratum/taint/impurity seeding, and
//! value-consumer adjacency construction for [`super::lattice`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule};

use super::effects::{compute_func_impurity, node_has_impure_output, node_touches_state};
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
///
/// Always reports the canonical minimum out-of-bounds or invalid ID so errors
/// never depend on hash-table iteration order.
pub(super) fn validate_root_spec(
    module: &ZirModule,
    spec: &WaveRootSpec,
) -> Result<(), ReactivePlanError> {
    let v_len = module.values.len();
    let n_len = module.nodes.len();
    if let Some(bad_v) = spec
        .init_once_values
        .iter()
        .chain(spec.wave_values.iter())
        .chain(spec.secret_values.iter())
        .chain(spec.untrusted_values.iter())
        .chain(spec.loop_induction_values.keys())
        .copied()
        .filter(|v| v.index() >= v_len)
        .min_by_key(|v| v.0)
    {
        return Err(ReactivePlanError::InvalidRootId {
            kind: "value",
            id: bad_v.0,
            count: v_len,
        });
    }
    if let Some(bad_loop_v) = spec
        .loop_induction_values
        .iter()
        .filter_map(|(&v, &depth)| (depth == 0).then_some(v))
        .min_by_key(|v| v.0)
    {
        return Err(ReactivePlanError::InvalidLoopDepth {
            value: bad_loop_v.0,
        });
    }
    if let Some(bad_n) = spec
        .secret_nodes
        .iter()
        .chain(spec.untrusted_nodes.iter())
        .chain(spec.impure_nodes.iter())
        .chain(spec.discharged_fallible_nodes.iter())
        .chain(spec.narrow_waist_nodes.iter())
        .chain(spec.loop_min_trips.keys())
        .chain(spec.finite_domain_cards.keys())
        .chain(spec.explicit_node_costs.keys())
        .copied()
        .filter(|n| n.index() >= n_len)
        .min_by_key(|n| n.0)
    {
        return Err(ReactivePlanError::InvalidRootId {
            kind: "node",
            id: bad_n.0,
            count: n_len,
        });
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
    seed_param_and_value_facts(module, spec, region_in_crypto, vals);
    seed_node_facts(
        module,
        spec,
        region_loop_depth,
        region_in_crypto,
        vals,
        node_strata,
        node_secret,
        node_untrusted,
        node_impure,
    );
}

fn seed_param_and_value_facts(
    module: &ZirModule,
    spec: &WaveRootSpec,
    region_in_crypto: &[bool],
    vals: &mut ValueState,
) {
    let called_funcs: FastHashSet<FuncId> = module
        .nodes
        .iter_enumerated()
        .filter_map(|(_, n)| match n.kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => Some(fid),
            _ => None,
        })
        .collect();
    let mut called_body_regions = FastHashSet::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if called_funcs.contains(&fid) {
            called_body_regions.insert(func.body);
        }
    }
    let wave_stratum = ChangeStratum::WaveReactive(spec.wave_depth);
    for (rid, reg) in module.regions.iter_enumerated() {
        let in_crypto = region_in_crypto.get(rid.index()).copied().unwrap_or(false);
        match reg.kind {
            RegionKind::Function => {
                let is_called = called_body_regions.contains(&rid);
                for &p in &reg.params {
                    if in_crypto {
                        vals.secret[p.index()] = true;
                        vals.strata[p.index()] = ChangeStratum::HotTransient;
                        continue;
                    }
                    let seed = if is_called && !spec.init_once_values.contains(&p) {
                        ChangeStratum::LoopInvariant(0)
                    } else {
                        ChangeStratum::InitOnce
                    };
                    vals.strata[p.index()] = vals.strata[p.index()].join(seed);
                }
            }
            RegionKind::Lambda => {
                for &p in &reg.params {
                    if in_crypto {
                        vals.secret[p.index()] = true;
                        vals.strata[p.index()] = ChangeStratum::HotTransient;
                        continue;
                    }
                    let seed = if spec.init_once_values.contains(&p) {
                        ChangeStratum::InitOnce
                    } else {
                        wave_stratum
                    };
                    vals.strata[p.index()] = vals.strata[p.index()].join(seed);
                }
            }
            _ => {}
        }
    }
    apply_spec_value_seeds(spec, wave_stratum, vals);
}

fn apply_spec_value_seeds(spec: &WaveRootSpec, wave_stratum: ChangeStratum, vals: &mut ValueState) {
    for &v in &spec.init_once_values {
        vals.strata[v.index()] = vals.strata[v.index()].join(ChangeStratum::InitOnce);
    }
    for (&v, &d) in &spec.loop_induction_values {
        vals.strata[v.index()] = vals.strata[v.index()].join(ChangeStratum::LoopInvariant(d));
    }
    for &v in &spec.wave_values {
        vals.strata[v.index()] = vals.strata[v.index()].join(wave_stratum);
    }
    for &v in &spec.secret_values {
        vals.secret[v.index()] = true;
        vals.strata[v.index()] = ChangeStratum::HotTransient;
    }
    for &v in &spec.untrusted_values {
        vals.untrusted[v.index()] = true;
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "populates node-level impurity, secret, untrusted, and loop-induction seed facts"
)]
fn seed_node_facts(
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
    let func_impure = compute_func_impurity(module);
    for (nid, node) in module.nodes.iter_enumerated() {
        let idx = nid.index();
        let is_port = matches!(node.kind, NodeKind::PortCall { .. });
        let impure_apply = match node.kind {
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => true,
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => func_impure.get(fid.index()).copied().unwrap_or(true),
            _ => false,
        };
        let out_impure = node_has_impure_output(module, nid);
        let touches_state = node_touches_state(module, nid);
        if is_port
            || impure_apply
            || out_impure
            || touches_state
            || spec.impure_nodes.contains(&nid)
        {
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

#[expect(
    clippy::too_many_arguments,
    reason = "propagates direct Apply outputs and call-site wave/taint args to callee params"
)]
pub(super) fn propagate_direct_apply(
    module: &ZirModule,
    callee: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    node_s: ChangeStratum,
    node_sec: bool,
    node_unt: bool,
    vals: &mut ValueState,
    changed: &mut Vec<ValueId>,
) {
    for &ov in outputs {
        vals.bump(ov, node_s, node_sec, node_unt, changed);
    }
    let Some(creg) = module
        .funcs
        .get(callee)
        .and_then(|f| module.regions.get(f.body))
    else {
        return;
    };
    for (slot, &pvid) in creg.params.iter().enumerate() {
        let Some(&arg) = inputs.get(slot) else {
            continue;
        };
        let call_s = match vals.strata[arg.index()] {
            s @ (ChangeStratum::WaveReactive(_) | ChangeStratum::HotTransient) => s,
            _ => ChangeStratum::Static,
        };
        vals.bump(
            pvid,
            call_s,
            vals.secret[arg.index()] | node_sec,
            vals.untrusted[arg.index()] | node_unt,
            changed,
        );
    }
}
