//! Multi-state `Theta` aggregate-state unpacking pass (`O(V + E)`).
//!
//! When a `NodeKind::Theta` loop carries a packed `Tuple` or `Record` state
//! (`PrimOp::TupleMake` / `PrimOp::RecordMake` / `PrimOp::RecordWith` chains)
//! whose loop parameter is only accessed via pure projections
//! (`PrimOp::TupleGet` / `PrimOp::RecordGet`, plus optional `RecordWith`
//! updates) inside the loop body, keeping the aggregate packed forces
//! per-iteration allocation and keeps nested collection reference counts at
//! `RC >= 2` (triggering `O(n)` copy-on-write cloning on `.push()` / `.set()`).
//!
//! This pass unpacks each qualifying aggregate `Theta` parameter (both
//! collection-bearing and pure-scalar tuples/records/generation frames) into
//! separate direct `Theta` parameters, folding entry/exit projections when the
//! aggregate does not escape so pure-scalar loops execute with `0 B` heap while
//! remaining 100% semantics- and aliasing-preserving.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::theta_unpack_rewrite::unpack_single_theta;
use crate::wave_o8_util::{compute_region_preorder_and_crypto, push_child_regions};

/// Maximum aggregate arity unpacked per `Theta` carried state slot.
pub const MAX_UNPACK_ARITY: usize = 16;

/// Maximum bounded unpack passes to unwrap nested packed aggregates/frames.
const MAX_UNPACK_PASSES: usize = 3;

/// Summary metrics returned by [`unpack_theta_aggregate_state`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThetaUnpackReport {
    /// Number of `Theta` loops inspected across the module.
    pub thetas_inspected: usize,
    /// Number of packed `Tuple`/`Record` carried slots unpacked into direct `Theta` params.
    pub slots_unpacked: usize,
    /// Total unpacked scalar/collection `Theta` parameters introduced.
    pub fields_unpacked: usize,
    /// Number of `TupleGet`/`RecordGet` projection nodes folded inside/around `Theta` loops.
    pub projections_folded: usize,
    /// Number of dead per-iteration `TupleMake`/`RecordMake`/`RecordWith` nodes eliminated.
    pub aggregates_eliminated: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum AggregateShape {
    Tuple { arity: usize },
    Record { keys: Vec<SymId> },
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum NextFieldSource {
    Value(ValueId),
    SelfParam(usize),
}

#[derive(Clone, Debug)]
pub(crate) struct UnpackPlan {
    pub(crate) slot: usize,
    pub(crate) shape: AggregateShape,
    pub(crate) make_nids: Vec<(NodeId, ValueId)>,
    pub(crate) next_fields: Vec<NextFieldSource>,
    pub(crate) field_facts: Vec<EdgeFact>,
    pub(crate) proj_nodes: Vec<(RegionId, NodeId, ValueId, usize)>,
}

type ClassifiedMake = (
    Vec<(NodeId, ValueId)>,
    AggregateShape,
    Vec<NextFieldSource>,
    Option<NodeId>,
);

/// Unpacks loop-carried `Tuple` and `Record` state slots in `NodeKind::Theta`
/// loops into separate direct `Theta` parameters so scalar generation frames
/// live in flat registers and Perceus keeps carried collections uniquely owned
/// (`RC == 1`) at `.push()` / `.set()` sites.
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

fn extract_record_make_fields(
    module: &ZirModule,
    ins: &[ValueId],
) -> Option<(Vec<SymId>, Vec<ValueId>)> {
    if ins.len() < 2 || ins.len() % 2 != 0 || ins.len() / 2 > MAX_UNPACK_ARITY {
        return None;
    }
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
    Some((keys, vals))
}

struct RecordWithChain {
    base: ValueId,
    makes: Vec<(NodeId, ValueId)>,
    updates: FastHashMap<SymId, ValueId>,
    last_nid: Option<NodeId>,
}

fn walk_record_with_chain(
    module: &ZirModule,
    body_rid: RegionId,
    start: ValueId,
) -> Option<RecordWithChain> {
    let mut chain_makes = Vec::new();
    let mut updates: FastHashMap<SymId, ValueId> = FastHashMap::default();
    let mut cur = start;
    let mut last_with_nid = None;
    for _ in 0..=(MAX_UNPACK_ARITY * 2) {
        let def = module.values.get(cur)?;
        if def.region != body_rid {
            break;
        }
        let ValueOrigin::NodeOutput { node: nid, .. } = def.origin else {
            break;
        };
        let Some(NodeKind::Prim(PrimOp::RecordWith(sym))) = module.nodes.get(nid).map(|n| n.kind)
        else {
            break;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        if ins.len() != 2 {
            return None;
        }
        updates.entry(sym).or_insert(ins[1]);
        chain_makes.push((nid, cur));
        last_with_nid = Some(nid);
        cur = ins[0];
    }
    (!chain_makes.is_empty()).then_some(RecordWithChain {
        base: cur,
        makes: chain_makes,
        updates,
        last_nid: last_with_nid,
    })
}

fn classify_record_with_chain(
    module: &ZirModule,
    body_rid: RegionId,
    param_val: ValueId,
    init_val: ValueId,
    next_val: ValueId,
) -> Option<ClassifiedMake> {
    let RecordWithChain {
        base: cur,
        makes: mut chain_makes,
        updates,
        last_nid: last_with_nid,
    } = walk_record_with_chain(module, body_rid, next_val)?;
    if cur == param_val {
        let ZirType::Record(fields) = &module.edge_fact(init_val)?.ty else {
            return None;
        };
        if fields.is_empty() || fields.len() > MAX_UNPACK_ARITY {
            return None;
        }
        let (mut keys, mut seen) = (Vec::with_capacity(fields.len()), FastHashSet::default());
        for (k, _) in fields {
            if !seen.insert(*k) {
                return None;
            }
            keys.push(*k);
        }
        if !updates.keys().all(|k| seen.contains(k)) {
            return None;
        }
        let next_fields = keys
            .iter()
            .enumerate()
            .map(|(idx, k)| match updates.get(k) {
                Some(&v) => NextFieldSource::Value(v),
                None => NextFieldSource::SelfParam(idx),
            })
            .collect();
        return Some((
            chain_makes,
            AggregateShape::Record { keys },
            next_fields,
            last_with_nid,
        ));
    }
    let def = module.values.get(cur)?;
    if def.region != body_rid {
        return None;
    }
    let ValueOrigin::NodeOutput { node: base_nid, .. } = def.origin else {
        return None;
    };
    if !matches!(
        module.nodes.get(base_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::RecordMake))
    ) {
        return None;
    }
    let (keys, vals) = extract_record_make_fields(module, module.node_inputs(base_nid)?)?;
    if !updates.keys().all(|k| keys.contains(k)) {
        return None;
    }
    let next_fields = keys
        .iter()
        .zip(vals)
        .map(|(k, base_v)| NextFieldSource::Value(updates.get(k).copied().unwrap_or(base_v)))
        .collect();
    chain_makes.push((base_nid, cur));
    Some((
        chain_makes,
        AggregateShape::Record { keys },
        next_fields,
        None,
    ))
}

fn classify_make_node(
    module: &ZirModule,
    body_rid: RegionId,
    param_val: ValueId,
    init_val: ValueId,
    next_val: ValueId,
) -> Option<ClassifiedMake> {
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
                vec![(nid, next_val)],
                AggregateShape::Tuple { arity: ins.len() },
                ins.iter().copied().map(NextFieldSource::Value).collect(),
                None,
            ))
        }
        NodeKind::Prim(PrimOp::RecordMake) => {
            let (keys, vals) = extract_record_make_fields(module, ins)?;
            Some((
                vec![(nid, next_val)],
                AggregateShape::Record { keys },
                vals.into_iter().map(NextFieldSource::Value).collect(),
                None,
            ))
        }
        NodeKind::Prim(PrimOp::RecordWith(_)) => {
            classify_record_with_chain(module, body_rid, param_val, init_val, next_val)
        }
        _ => None,
    }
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

pub(crate) fn collect_aggregate_projections(
    module: &ZirModule,
    root_rid: RegionId,
    target_val: ValueId,
    shape: &AggregateShape,
    allowed_with_root: Option<NodeId>,
    require_non_empty: bool,
) -> Option<Vec<(RegionId, NodeId, ValueId, usize)>> {
    let mut projs = Vec::new();
    let mut stack = vec![(root_rid, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            if reg.results.contains(&target_val) {
                return None;
            }
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    let ins = module.node_inputs(nid).unwrap_or(&[]);
                    if ins.contains(&target_val) {
                        if allowed_with_root == Some(nid)
                            && ins.len() == 2
                            && ins[0] == target_val
                            && ins[1] != target_val
                        {
                            push_child_regions(module, node.kind, false, &mut stack);
                            continue;
                        }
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
    (!require_non_empty || !projs.is_empty() || allowed_with_root.is_some()).then_some(projs)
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
            let Some((make_nids, shape, next_fields, allowed_with_root)) =
                classify_make_node(module, body_rid, param_val, init_val, next_val)
            else {
                continue;
            };
            let Some(field_facts) = field_facts_for_init(module, init_val, &shape) else {
                continue;
            };
            if field_facts
                .iter()
                .any(|f| matches!(f.ty, ZirType::State(_)))
            {
                continue;
            }
            let Some(proj_nodes) = collect_aggregate_projections(
                module,
                body_rid,
                param_val,
                &shape,
                allowed_with_root,
                true,
            ) else {
                continue;
            };
            plans.push(UnpackPlan {
                slot,
                shape,
                make_nids,
                next_fields,
                field_facts,
                proj_nodes,
            });
        }
    }
    plans
}
