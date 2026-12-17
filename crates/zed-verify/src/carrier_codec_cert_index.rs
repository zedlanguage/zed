//! Single-pass `O(V + E)` structural module indexing and stage-DAG verification
//! helpers for [`crate::carrier_codec_cert::verify_carrier_codec_cert`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use crate::carrier_codec_cert::{
    CarrierCodecCertError, CarrierCodecFuseCert, CarrierCodecStageClaim, StageRateKind,
};

/// Single-pass `O(V + E)` structural index over a [`ZirModule`].
pub(crate) struct ModuleIndex {
    pub(crate) node_to_func: Vec<Option<FuncId>>,
    pub(crate) value_consumers: Vec<Vec<NodeId>>,
    pub(crate) region_result_values: Vec<bool>,
    pub(crate) cryptosafe_funcs: Vec<bool>,
    pub(crate) foreign_funcs: Vec<bool>,
    pub(crate) func_else_atoms: Vec<Vec<String>>,
    pub(crate) func_fuel_atom_counts: Vec<usize>,
    pub(crate) func_prim_counts: Vec<FastHashMap<PrimOp, usize>>,
}

/// Resolved `O(S + N)` stage index built during stage & acyclicity verification.
pub(crate) struct StageIndex {
    pub(crate) node_to_stage: FastHashMap<NodeId, usize>,
    pub(crate) fused_funcs: Vec<FuncId>,
}

pub(crate) fn normalize_atom(raw: &str) -> &str {
    raw.strip_prefix('#').unwrap_or(raw)
}

fn is_fuel_atom(name: &str) -> bool {
    normalize_atom(name) == "fuelExhausted"
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(rs) = module.gamma_branches(branches) {
                for &r in rs.iter().rev() {
                    stack.push(r);
                }
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(def) = default_arm {
                stack.push(def);
            }
            if let Some(arm_slice) = module.else_arms(arms) {
                for arm in arm_slice.iter().rev() {
                    stack.push(arm.handler);
                }
            }
            stack.push(body);
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

fn record_node_index(
    module: &ZirModule,
    interner: &Interner,
    f_idx: usize,
    fid: FuncId,
    nid: NodeId,
    idx: &mut ModuleIndex,
    stack: &mut Vec<RegionId>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    idx.node_to_func[nid.0 as usize] = Some(fid);
    if let Some(inputs) = module.node_inputs(nid) {
        for &vid in inputs {
            if let Some(slot) = idx.value_consumers.get_mut(vid.0 as usize) {
                slot.push(nid);
            }
        }
    }
    match node.kind {
        NodeKind::Prim(op) => {
            *idx.func_prim_counts[f_idx].entry(op).or_insert(0) += 1;
        }
        NodeKind::Const(cid) => {
            if let Some(ConstVal::Atom(sym)) = module.const_val(cid)
                && is_fuel_atom(interner.resolve(*sym).unwrap_or(""))
            {
                idx.func_fuel_atom_counts[f_idx] += 1;
            }
        }
        NodeKind::ElseHandle { arms, .. } => {
            if let Some(arm_slice) = module.else_arms(arms) {
                for arm in arm_slice {
                    let atom_name = interner.resolve(arm.atom).unwrap_or("");
                    if is_fuel_atom(atom_name) {
                        idx.func_fuel_atom_counts[f_idx] += 1;
                    }
                    idx.func_else_atoms[f_idx].push(normalize_atom(atom_name).to_string());
                }
            }
        }
        _ => {}
    }
    push_child_regions(module, node.kind, stack);
}

/// Builds a linear-time structural index of `module` in one deterministic traversal.
pub(crate) fn build_module_index(module: &ZirModule, interner: &Interner) -> ModuleIndex {
    let n_funcs = module.funcs.len();
    let n_nodes = module.nodes.len();
    let n_vals = module.values.len();

    let mut idx = ModuleIndex {
        node_to_func: vec![None; n_nodes],
        value_consumers: vec![Vec::new(); n_vals],
        region_result_values: vec![false; n_vals],
        cryptosafe_funcs: vec![false; n_funcs],
        foreign_funcs: vec![false; n_funcs],
        func_else_atoms: vec![Vec::new(); n_funcs],
        func_fuel_atom_counts: vec![0; n_funcs],
        func_prim_counts: vec![FastHashMap::default(); n_funcs],
    };

    for &cf in &module.cryptosafe_funcs {
        idx.cryptosafe_funcs[cf.0 as usize] = true;
    }
    for fi in &module.foreign_imports {
        idx.foreign_funcs[fi.func.0 as usize] = true;
    }

    let mut visited_regions = vec![false; module.regions.len()];
    let mut stack = Vec::new();
    for f_idx in 0..n_funcs {
        let fid = FuncId(f_idx as u32);
        if let Some(fdef) = module.funcs.get(fid) {
            stack.push(fdef.body);
        }
        while let Some(rid) = stack.pop() {
            let r_idx = rid.0 as usize;
            if visited_regions.get(r_idx).copied().unwrap_or(true) {
                continue;
            }
            visited_regions[r_idx] = true;
            if let Some(reg) = module.regions.get(rid) {
                for &rv in &reg.results {
                    idx.region_result_values[rv.0 as usize] = true;
                }
                for &nid in &reg.nodes {
                    record_node_index(module, interner, f_idx, fid, nid, &mut idx, &mut stack);
                }
            }
        }
    }
    idx
}

pub(crate) fn node_has_state_edge(module: &ZirModule, nid: NodeId) -> bool {
    let check_val = |vid: ValueId| {
        module
            .edge_fact(vid)
            .is_some_and(|ef| matches!(ef.ty, ZirType::State(_)))
    };
    let in_state = module
        .node_inputs(nid)
        .is_some_and(|ins| ins.iter().copied().any(check_val));
    let out_state = module
        .node_outputs(nid)
        .is_some_and(|outs| outs.iter().copied().any(check_val));
    in_state || out_state
}

fn check_single_stage_node(
    module: &ZirModule,
    mod_idx: &ModuleIndex,
    st: &CarrierCodecStageClaim,
    nid: NodeId,
) -> Result<(), CarrierCodecCertError> {
    let Some(node) = module.nodes.get(nid) else {
        return Err(CarrierCodecCertError::InvalidNode {
            stage_id: st.stage_id,
            node: nid,
            reason: "node id out of bounds in pre_zir",
        });
    };
    if mod_idx.node_to_func.get(nid.0 as usize).copied().flatten() != Some(st.func) {
        return Err(CarrierCodecCertError::InvalidNode {
            stage_id: st.stage_id,
            node: nid,
            reason: "node does not belong to claimed stage function",
        });
    }
    if matches!(node.kind, NodeKind::PortCall { .. }) {
        return Err(CarrierCodecCertError::ImpureStageNode {
            stage_id: st.stage_id,
            node: nid,
            reason: "stage contains impure PortCall",
        });
    }
    if node_has_state_edge(module, nid) {
        return Err(CarrierCodecCertError::ImpureStageNode {
            stage_id: st.stage_id,
            node: nid,
            reason: "stage node carries linear State(port) token",
        });
    }
    match node.kind {
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => Err(CarrierCodecCertError::ImpureStageNode {
            stage_id: st.stage_id,
            node: nid,
            reason: "stage contains opaque indirect closure Apply",
        }),
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            if mod_idx
                .cryptosafe_funcs
                .get(callee.0 as usize)
                .copied()
                .unwrap_or(false)
            {
                return Err(CarrierCodecCertError::CryptosafeViolation {
                    stage_id: st.stage_id,
                    reason: "stage directly calls a @cryptosafe function",
                });
            }
            if mod_idx
                .foreign_funcs
                .get(callee.0 as usize)
                .copied()
                .unwrap_or(false)
            {
                return Err(CarrierCodecCertError::ImpureStageNode {
                    stage_id: st.stage_id,
                    node: nid,
                    reason: "stage directly calls an impure @foreign import",
                });
            }
            Ok(())
        }
        NodeKind::ParBool {
            full_scan: true, ..
        } => Err(CarrierCodecCertError::CryptosafeViolation {
            stage_id: st.stage_id,
            reason: "stage crosses a @cryptosafe full-scan ParBool region",
        }),
        _ => Ok(()),
    }
}

fn check_stage_dag_acyclic(
    stages: &[CarrierCodecStageClaim],
    id_to_pos: &FastHashMap<u32, usize>,
) -> Result<(), CarrierCodecCertError> {
    let n = stages.len();
    let mut in_deg = vec![0usize; n];
    for st in stages {
        if st.rate == StageRateKind::TerminalSink
            && (st.downstream_stage.is_some() || st.output_carrier.is_some())
        {
            return Err(CarrierCodecCertError::CyclicStageDependency {
                stage_id: st.stage_id,
                reason: "TerminalSink must not declare downstream_stage or output_carrier",
            });
        }
        if let Some(dst_id) = st.downstream_stage {
            let Some(&dst_pos) = id_to_pos.get(&dst_id) else {
                return Err(CarrierCodecCertError::CyclicStageDependency {
                    stage_id: st.stage_id,
                    reason: "downstream_stage references unknown stage_id",
                });
            };
            in_deg[dst_pos] += 1;
        }
    }
    let mut queue: Vec<usize> = in_deg
        .iter()
        .enumerate()
        .filter_map(|(i, &d)| (d == 0).then_some(i))
        .collect();
    let mut visited = 0usize;
    while let Some(u) = queue.pop() {
        visited += 1;
        if let Some(dst_id) = stages[u].downstream_stage
            && let Some(&v) = id_to_pos.get(&dst_id)
        {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                queue.push(v);
            }
        }
    }
    if visited != n {
        let offending = in_deg
            .iter()
            .enumerate()
            .find_map(|(i, &d)| (d > 0).then_some(stages[i].stage_id))
            .unwrap_or(0);
        return Err(CarrierCodecCertError::CyclicStageDependency {
            stage_id: offending,
            reason: "cyclic stage dependency detected in fusion chain",
        });
    }
    Ok(())
}

/// Verifies stage structure, `@cryptosafe` & purity isolation, and DAG acyclicity in `O(S + N)`.
pub(crate) fn check_stages_and_acyclic(
    pre_zir: &ZirModule,
    pre_idx: &ModuleIndex,
    post_zir: &ZirModule,
    post_idx: &ModuleIndex,
    cert: &CarrierCodecFuseCert,
) -> Result<StageIndex, CarrierCodecCertError> {
    if !cert.cryptosafe_excluded {
        return Err(CarrierCodecCertError::CryptosafeViolation {
            stage_id: cert.stages[0].stage_id,
            reason: "certificate failed to attest cryptosafe_excluded = true",
        });
    }
    let mut id_to_pos = FastHashMap::default();
    let mut node_to_stage = FastHashMap::default();
    let mut seen_funcs = FastHashSet::default();
    let mut fused_funcs = Vec::new();

    for (pos, st) in cert.stages.iter().enumerate() {
        if id_to_pos.insert(st.stage_id, pos).is_some() {
            return Err(CarrierCodecCertError::CyclicStageDependency {
                stage_id: st.stage_id,
                reason: "duplicate stage_id in stage chain",
            });
        }
        let f_idx = st.func.0 as usize;
        if f_idx >= pre_zir.funcs.len() || f_idx >= post_zir.funcs.len() {
            return Err(CarrierCodecCertError::InvalidFunc {
                stage_id: st.stage_id,
                func: st.func,
            });
        }
        if pre_idx.cryptosafe_funcs[f_idx] || post_idx.cryptosafe_funcs[f_idx] {
            return Err(CarrierCodecCertError::CryptosafeViolation {
                stage_id: st.stage_id,
                reason: "stage resides in a @cryptosafe function",
            });
        }
        if st.stage_nodes.is_empty() {
            return Err(CarrierCodecCertError::InvalidNode {
                stage_id: st.stage_id,
                node: NodeId(0),
                reason: "stage must declare at least one pre_zir node",
            });
        }
        if seen_funcs.insert(st.func) {
            fused_funcs.push(st.func);
        }
        for &nid in &st.stage_nodes {
            check_single_stage_node(pre_zir, pre_idx, st, nid)?;
            if node_to_stage.insert(nid, pos).is_some() {
                return Err(CarrierCodecCertError::InvalidNode {
                    stage_id: st.stage_id,
                    node: nid,
                    reason: "pre_zir node claimed by multiple stages",
                });
            }
        }
    }

    check_stage_dag_acyclic(&cert.stages, &id_to_pos)?;
    Ok(StageIndex {
        node_to_stage,
        fused_funcs,
    })
}
