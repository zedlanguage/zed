//! Multi-state `Theta` aggregate-state unpacking pass (`O(V + E)`).
//!
//! When a `NodeKind::Theta` loop carries a packed `Tuple` or `Record` state
//! (`PrimOp::TupleMake` / `PrimOp::RecordMake`) whose loop parameter is only
//! accessed via pure projections (`PrimOp::TupleGet` / `PrimOp::RecordGet`)
//! inside the loop body, holding the enclosing aggregate alive across multiple
//! projections keeps each element's reference count at `RC >= 2`, forcing
//! `O(n)` copy-on-write cloning on every `.push()` / `.set()`.
//!
//! This pass unpacks each qualifying aggregate `Theta` parameter into separate
//! direct `Theta` parameters (projected once before the loop and reconstructed
//! once after exit), eliminating per-iteration aggregate allocation and
//! preserving `RC == 1` in-place mutation under Perceus while remaining
//! 100% semantics- and aliasing-preserving.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::theta_unpack_rewrite::unpack_single_theta;
use crate::wave_o8_util::{compute_region_preorder_and_crypto, push_child_regions};

/// Maximum aggregate arity unpacked per `Theta` carried state slot.
pub const MAX_UNPACK_ARITY: usize = 16;

/// Maximum bounded unpack passes to unwrap nested packed aggregates.
const MAX_UNPACK_PASSES: usize = 2;

/// Summary metrics returned by [`unpack_theta_aggregate_state`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThetaUnpackReport {
    /// Number of `Theta` loops inspected across the module.
    pub thetas_inspected: usize,
    /// Number of packed `Tuple`/`Record` carried slots unpacked into direct `Theta` params.
    pub slots_unpacked: usize,
    /// Total unpacked scalar/collection `Theta` parameters introduced.
    pub fields_unpacked: usize,
    /// Number of `TupleGet`/`RecordGet` projection nodes folded inside `Theta` bodies.
    pub projections_folded: usize,
    /// Number of dead per-iteration `TupleMake`/`RecordMake` nodes eliminated from `Theta` bodies.
    pub aggregates_eliminated: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum AggregateShape {
    Tuple { arity: usize },
    Record { keys: Vec<SymId> },
}

#[derive(Clone, Debug)]
pub(crate) struct UnpackPlan {
    pub(crate) slot: usize,
    pub(crate) shape: AggregateShape,
    pub(crate) make_nid: NodeId,
    pub(crate) next_fields: Vec<ValueId>,
    pub(crate) field_facts: Vec<EdgeFact>,
    pub(crate) proj_nodes: Vec<(RegionId, NodeId, ValueId, usize)>,
}

/// Unpacks loop-carried `Tuple` and `Record` state slots in `NodeKind::Theta`
/// loops into separate direct `Theta` parameters so Perceus keeps each carried
/// collection uniquely owned (`RC == 1`) at `.push()` / `.set()` sites.
///
/// # Errors
/// Returns [`ZirError`] if the input module fails structural validation.
pub fn unpack_theta_aggregate_state(module: &mut ZirModule) -> Result<ThetaUnpackReport, ZirError> {
    validate_module(module)?;
    let report = unpack_theta_aggregate_state_validated(module);
    if report.slots_unpacked > 0 {
        validate_module(module)?;
    }
    Ok(report)
}

/// Unpacks loop-carried `Tuple` and `Record` state slots on an already-validated
/// [`ZirModule`], clearing stale `ddg_ranks` whenever any slot is unpacked.
pub fn unpack_theta_aggregate_state_validated(module: &mut ZirModule) -> ThetaUnpackReport {
    let mut report = ThetaUnpackReport::default();
    for pass in 0..MAX_UNPACK_PASSES {
        let prev_unpacked = report.slots_unpacked;
        let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
        for &parent_rid in &preorder {
            if in_crypto.get(parent_rid.index()).copied().unwrap_or(false) {
                continue;
            }
            let node_ids = module
                .regions
                .get(parent_rid)
                .map(|r| r.nodes.clone())
                .unwrap_or_default();
            for &theta_nid in &node_ids {
                if let Some(NodeKind::Theta { body }) = module.nodes.get(theta_nid).map(|n| n.kind)
                {
                    if pass == 0 {
                        report.thetas_inspected += 1;
                    }
                    unpack_single_theta(module, parent_rid, theta_nid, body, &mut report);
                }
            }
        }
        if report.slots_unpacked == prev_unpacked {
            break;
        }
    }
    if report.slots_unpacked > 0 {
        module.ddg_ranks.clear();
    }
    report
}

fn region_has_load_param(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    if matches!(node.kind, NodeKind::LoadParam { .. }) {
                        return true;
                    }
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    false
}

pub(crate) fn extract_const_atom(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    module.values.get(vid).and_then(|def| {
        let ValueOrigin::NodeOutput { node: nid, .. } = def.origin else {
            return None;
        };
        module.nodes.get(nid).and_then(|node| {
            let NodeKind::Const(cid) = node.kind else {
                return None;
            };
            module.consts.get(cid).and_then(|cv| match cv {
                ConstVal::Atom(sym) => Some(*sym),
                _ => None,
            })
        })
    })
}

fn classify_make_node(
    module: &ZirModule,
    body_rid: RegionId,
    next_val: ValueId,
) -> Option<(NodeId, AggregateShape, Vec<ValueId>)> {
    let nid = module.values.get(next_val).and_then(|def| {
        if def.region != body_rid {
            return None;
        }
        match def.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            ValueOrigin::RegionParam { .. } => None,
        }
    })?;
    let kind = module.nodes.get(nid).map(|n| n.kind)?;
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    match kind {
        NodeKind::Prim(PrimOp::TupleMake) if !ins.is_empty() && ins.len() <= MAX_UNPACK_ARITY => {
            Some((
                nid,
                AggregateShape::Tuple { arity: ins.len() },
                ins.to_vec(),
            ))
        }
        NodeKind::Prim(PrimOp::RecordMake)
            if ins.len() >= 2 && ins.len() % 2 == 0 && ins.len() / 2 <= MAX_UNPACK_ARITY =>
        {
            let k = ins.len() / 2;
            let (mut keys, mut vals, mut seen) = (
                Vec::with_capacity(k),
                Vec::with_capacity(k),
                FastHashSet::default(),
            );
            for j in 0..k {
                let sym = extract_const_atom(module, ins[2 * j])?;
                if !seen.insert(sym) {
                    return None;
                }
                keys.push(sym);
                vals.push(ins[2 * j + 1]);
            }
            Some((nid, AggregateShape::Record { keys }, vals))
        }
        _ => None,
    }
}

fn is_immediate_scalar(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::F64
            | ZirType::F32
            | ZirType::Atom(_)
            | ZirType::State(_)
    )
}

fn field_facts_for_init(
    module: &ZirModule,
    init_val: ValueId,
    shape: &AggregateShape,
) -> Option<Vec<EdgeFact>> {
    module
        .edge_fact(init_val)
        .and_then(|init_fact| match (shape, &init_fact.ty) {
            (AggregateShape::Tuple { arity }, ZirType::Tuple(tys)) if tys.len() == *arity => {
                Some(tys.iter().cloned().map(EdgeFact::typed).collect())
            }
            (AggregateShape::Record { keys }, ZirType::Record(fields))
                if fields.len() == keys.len() =>
            {
                let mut out = Vec::with_capacity(keys.len());
                for &sym in keys {
                    let (_, ty) = fields.iter().find(|(k, _)| *k == sym)?;
                    out.push(EdgeFact::typed(ty.clone()));
                }
                Some(out)
            }
            _ => None,
        })
}

fn collect_param_projections(
    module: &ZirModule,
    body_rid: RegionId,
    param_val: ValueId,
    shape: &AggregateShape,
) -> Option<Vec<(RegionId, NodeId, ValueId, usize)>> {
    let mut projs = Vec::new();
    let mut stack = vec![(body_rid, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            if reg.results.contains(&param_val) {
                return None;
            }
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    let ins = module.node_inputs(nid).unwrap_or(&[]);
                    if ins.contains(&param_val) {
                        if ins.len() != 1 {
                            return None;
                        }
                        let field_idx = match (shape, node.kind) {
                            (
                                AggregateShape::Tuple { arity },
                                NodeKind::Prim(PrimOp::TupleGet(idx)),
                            ) if (idx as usize) < *arity => idx as usize,
                            (
                                AggregateShape::Record { keys },
                                NodeKind::Prim(PrimOp::RecordGet(sym)),
                            ) => keys.iter().position(|&k| k == sym)?,
                            _ => return None,
                        };
                        for &out_v in module.node_outputs(nid).unwrap_or(&[]).iter().take(1) {
                            projs.push((rid, nid, out_v, field_idx));
                        }
                    }
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    (!projs.is_empty()).then_some(projs)
}

pub(crate) fn detect_theta_plans(
    module: &ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
) -> Vec<UnpackPlan> {
    if region_has_load_param(module, body_rid) {
        return Vec::new();
    }
    let inputs = module.node_inputs(theta_nid).unwrap_or(&[]);
    let mut plans = Vec::new();
    for body_reg in module.regions.get(body_rid).as_slice() {
        for slot in 0..body_reg.params.len() {
            let (init_val, param_val, next_val) = (
                inputs[slot],
                body_reg.params[slot],
                body_reg.results[slot + 1],
            );
            let Some((make_nid, shape, next_fields)) =
                classify_make_node(module, body_rid, next_val)
            else {
                continue;
            };
            let Some(field_facts) = field_facts_for_init(module, init_val, &shape) else {
                continue;
            };
            if field_facts.iter().all(|f| is_immediate_scalar(&f.ty)) {
                continue;
            }
            let Some(proj_nodes) = collect_param_projections(module, body_rid, param_val, &shape)
            else {
                continue;
            };
            plans.push(UnpackPlan {
                slot,
                shape,
                make_nid,
                next_fields,
                field_facts,
                proj_nodes,
            });
        }
    }
    plans
}
