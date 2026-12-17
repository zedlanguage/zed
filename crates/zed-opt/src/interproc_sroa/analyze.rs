//! Strictly `O(V + E)` single-pass discovery for UMP-3A inter-procedural SROA.

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_hash::FastHashMap;
use zed_verify::{
    InterprocSroaEntry, InterprocSroaEntryKind, MAX_INTERPROC_SROA_FIELDS,
    MAX_INTERPROC_SROA_MAP_KEYS, SroaAggShape, extract_const_scalar_key, extract_shape_from_make,
};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule,
};

use super::InterprocSroaConfig;
use super::scan::{
    ModuleScan, ValUse, extract_canonical_field_vals, merge_field_fact, projection_field_index,
    repr_conflict, scan_module, val_repr,
};

type ParamPlanMap = FastHashMap<(FuncId, u32), ParamPlan>;
type ReturnPlanMap = FastHashMap<(FuncId, u32), ReturnPlan>;

#[derive(Clone)]
pub(crate) struct ParamPlan {
    pub(crate) shape: SroaAggShape,
    pub(crate) field_facts: Vec<EdgeFact>,
    pub(crate) projs: Vec<(NodeId, ValueId, usize)>,
}

#[derive(Clone)]
pub(crate) struct ReturnPlan {
    pub(crate) shape: SroaAggShape,
    pub(crate) make_nid: NodeId,
    pub(crate) field_vals: Vec<ValueId>,
    pub(crate) field_facts: Vec<EdgeFact>,
    pub(crate) call_projs: FastHashMap<NodeId, Vec<(NodeId, ValueId, usize)>>,
}

pub(crate) struct InterprocSroaPlan {
    pub(crate) entries: Vec<InterprocSroaEntry>,
    pub(crate) param_plans: FastHashMap<(FuncId, u32), ParamPlan>,
    pub(crate) return_plans: FastHashMap<(FuncId, u32), ReturnPlan>,
    pub(crate) calls_to: Vec<Vec<NodeId>>,
}

impl InterprocSroaPlan {
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

struct ParamCand {
    shape: Option<SroaAggShape>,
    forwarded_from: Vec<(FuncId, u32)>,
    make_nids: Vec<NodeId>,
    projs: Vec<(NodeId, ValueId)>,
}

struct ReturnCand {
    shape: SroaAggShape,
    make_nid: NodeId,
    field_vals: Vec<ValueId>,
    field_facts: Vec<EdgeFact>,
    forwarded_to: Vec<(FuncId, u32)>,
    call_projs: FastHashMap<NodeId, Vec<(NodeId, ValueId, usize)>>,
}

pub(crate) fn analyze_interproc_sroa(
    module: &ZirModule,
    cfg: &InterprocSroaConfig,
) -> InterprocSroaPlan {
    let scan = scan_module(module);
    let max_fields = cfg.max_fields.min(MAX_INTERPROC_SROA_FIELDS);
    let max_map_keys = cfg.max_map_keys.min(MAX_INTERPROC_SROA_MAP_KEYS);

    let mut ret_cands = discover_return_cands(module, &scan, max_fields);
    let mut param_cands = discover_param_cands(module, &scan, max_fields, max_map_keys);

    resolve_and_prune_chains(&mut param_cands, &mut ret_cands);
    let (param_plans, return_plans) = finalize_plans(module, param_cands, ret_cands);
    let entries = build_sorted_entries(&param_plans, &return_plans);
    InterprocSroaPlan {
        entries,
        param_plans,
        return_plans,
        calls_to: scan.calls_to,
    }
}

fn discover_return_cands(
    module: &ZirModule,
    scan: &ModuleScan,
    max_fields: usize,
) -> FastHashMap<(FuncId, u32), ReturnCand> {
    let mut out = FastHashMap::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if scan.isolated.contains(fid.index()) || scan.calls_to[fid.index()].is_empty() {
            continue;
        }
        let Some(body) = module.regions.get(func.body) else {
            continue;
        };
        for (slot_idx, &ret_vid) in body.results.iter().enumerate() {
            let Ok(slot) = u32::try_from(slot_idx) else {
                continue;
            };
            if let Some(cand) = analyze_return_slot(module, scan, fid, slot, ret_vid, max_fields) {
                out.insert((fid, slot), cand);
            }
        }
    }
    out
}

fn analyze_return_slot(
    module: &ZirModule,
    scan: &ModuleScan,
    fid: FuncId,
    slot: u32,
    ret_vid: ValueId,
    max_fields: usize,
) -> Option<ReturnCand> {
    let ValueOrigin::NodeOutput { node: make_nid, .. } =
        module.values.as_slice()[ret_vid.index()].origin
    else {
        return None;
    };
    let shape = extract_shape_from_make(module, make_nid)?;
    if matches!(shape, SroaAggShape::Map(_)) || shape.field_count() > max_fields {
        return None;
    }
    let field_vals = extract_canonical_field_vals(module, make_nid, &shape);
    let field_facts: Vec<EdgeFact> = field_vals
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let mut forwarded_to = Vec::new();
    let mut call_projs = FastHashMap::default();
    for &call_nid in &scan.calls_to[fid.index()] {
        let res_vid = *module
            .node_outputs(call_nid)
            .unwrap_or(&[])
            .get(slot as usize)?;
        let mut projs = Vec::new();
        for &u in &scan.val_uses[res_vid.index()] {
            let ValUse::NodeInput {
                region,
                node: nid,
                input_idx,
            } = u
            else {
                return None;
            };
            if scan.in_crypto[region.index()] {
                return None;
            }
            let kind = module.nodes.as_slice()[nid.index()].kind;
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if let NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } = kind
            {
                forwarded_to.push((callee, u32::try_from(input_idx).unwrap_or(u32::MAX)));
                continue;
            }
            let fidx = projection_field_index(module, kind, ins, res_vid, &shape)?;
            let out_vid = module.node_outputs(nid).unwrap_or(&[])[0];
            if repr_conflict(field_facts[fidx].value_repr(), val_repr(module, out_vid)) {
                return None;
            }
            projs.push((nid, out_vid, fidx));
        }
        call_projs.insert(call_nid, projs);
    }
    Some(ReturnCand {
        shape,
        make_nid,
        field_vals,
        field_facts,
        forwarded_to,
        call_projs,
    })
}

fn discover_param_cands(
    module: &ZirModule,
    scan: &ModuleScan,
    max_fields: usize,
    max_map_keys: usize,
) -> FastHashMap<(FuncId, u32), ParamCand> {
    let mut out = FastHashMap::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if scan.isolated.contains(fid.index()) || scan.calls_to[fid.index()].is_empty() {
            continue;
        }
        for body in module.regions.get(func.body).as_slice() {
            let mut load_params = BitSet::with_capacity(body.params.len());
            for &nid in &body.nodes {
                if let Some(node) = module.nodes.get(nid)
                    && let NodeKind::LoadParam { index } = node.kind
                    && (index as usize) < body.params.len()
                {
                    load_params.insert(index as usize);
                }
            }
            for (slot_idx, &param_vid) in body.params.iter().enumerate() {
                if load_params.contains(slot_idx) {
                    continue;
                }
                let slot = u32::try_from(slot_idx).unwrap_or(u32::MAX);
                if let Some(cand) =
                    analyze_param_slot(module, scan, fid, slot, param_vid, max_fields, max_map_keys)
                {
                    out.insert((fid, slot), cand);
                }
            }
        }
    }
    out
}

fn analyze_param_slot(
    module: &ZirModule,
    scan: &ModuleScan,
    fid: FuncId,
    slot: u32,
    param_vid: ValueId,
    max_fields: usize,
    max_map_keys: usize,
) -> Option<ParamCand> {
    let (mut shape, mut forwarded_from, mut make_nids) = (None, Vec::new(), Vec::new());
    for &call_nid in &scan.calls_to[fid.index()] {
        let arg_vid = *module
            .node_inputs(call_nid)
            .unwrap_or(&[])
            .get(slot as usize)?;
        let ValueOrigin::NodeOutput {
            node: src_nid,
            index: out_idx,
        } = module.values.as_slice()[arg_vid.index()].origin
        else {
            return None;
        };
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(producer),
        } = module.nodes.as_slice()[src_nid.index()].kind
        {
            forwarded_from.push((producer, out_idx));
            continue;
        }
        let s = extract_shape_from_make(module, src_nid)?;
        let limit = match s {
            SroaAggShape::Map(_) => max_map_keys,
            SroaAggShape::Record(_) | SroaAggShape::Tuple(_) => max_fields,
        };
        if s.field_count() > limit {
            return None;
        }
        match &shape {
            Some(prev) if prev != &s => return None,
            None => shape = Some(s),
            _ => {}
        }
        make_nids.push(src_nid);
    }
    let mut projs = Vec::new();
    for &u in &scan.val_uses[param_vid.index()] {
        let ValUse::NodeInput {
            region, node: nid, ..
        } = u
        else {
            return None;
        };
        if scan.in_crypto[region.index()] {
            return None;
        }
        let kind = module.nodes.as_slice()[nid.index()].kind;
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let ok_kind = match kind {
            NodeKind::Prim(PrimOp::RecordGet(_) | PrimOp::TupleGet(_)) => ins == [param_vid],
            NodeKind::Prim(PrimOp::MapGet) => {
                ins.len() == 2
                    && ins[0] == param_vid
                    && extract_const_scalar_key(module, ins[1]).is_some()
            }
            _ => false,
        };
        if !ok_kind {
            return None;
        }
        projs.push((nid, module.node_outputs(nid).unwrap_or(&[])[0]));
    }
    Some(ParamCand {
        shape,
        forwarded_from,
        make_nids,
        projs,
    })
}

fn resolve_and_prune_chains(
    param_cands: &mut FastHashMap<(FuncId, u32), ParamCand>,
    ret_cands: &mut FastHashMap<(FuncId, u32), ReturnCand>,
) {
    loop {
        let mut changed = false;
        let pkeys: Vec<(FuncId, u32)> = param_cands.keys().copied().collect();
        for key in pkeys {
            let mut resolved_shape = param_cands[&key].shape.clone();
            let mut valid = true;
            for &prod_key in &param_cands[&key].forwarded_from {
                let Some(rc) = ret_cands.get(&prod_key) else {
                    valid = false;
                    break;
                };
                match &resolved_shape {
                    Some(prev) if prev != &rc.shape => {
                        valid = false;
                        break;
                    }
                    None => resolved_shape = Some(rc.shape.clone()),
                    _ => {}
                }
            }
            if !valid || resolved_shape.is_none() {
                param_cands.remove(&key);
                changed = true;
            } else if param_cands[&key].shape.is_none()
                && let Some(cand) = param_cands.get_mut(&key)
            {
                cand.shape = resolved_shape;
                changed = true;
            }
        }
        let rkeys: Vec<(FuncId, u32)> = ret_cands.keys().copied().collect();
        for key in rkeys {
            let rshape = ret_cands[&key].shape.clone();
            let ok = ret_cands[&key]
                .forwarded_to
                .iter()
                .all(|pk| param_cands.get(pk).and_then(|p| p.shape.as_ref()) == Some(&rshape));
            if !ok {
                ret_cands.remove(&key);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn finalize_plans(
    module: &ZirModule,
    mut param_cands: FastHashMap<(FuncId, u32), ParamCand>,
    mut ret_cands: FastHashMap<(FuncId, u32), ReturnCand>,
) -> (ParamPlanMap, ReturnPlanMap) {
    let mut param_plans = FastHashMap::default();
    loop {
        param_plans.clear();
        let mut removed = false;
        let pkeys: Vec<(FuncId, u32)> = param_cands.keys().copied().collect();
        for key in pkeys {
            if let Some(plan) = build_param_plan(module, &param_cands[&key], &ret_cands) {
                param_plans.insert(key, plan);
            } else {
                param_cands.remove(&key);
                removed = true;
            }
        }
        if !removed {
            break;
        }
        resolve_and_prune_chains(&mut param_cands, &mut ret_cands);
    }
    let return_plans = ret_cands
        .into_iter()
        .map(|(k, rc)| {
            (
                k,
                ReturnPlan {
                    shape: rc.shape,
                    make_nid: rc.make_nid,
                    field_vals: rc.field_vals,
                    field_facts: rc.field_facts,
                    call_projs: rc.call_projs,
                },
            )
        })
        .collect();
    (param_plans, return_plans)
}

fn build_param_plan(
    module: &ZirModule,
    cand: &ParamCand,
    ret_cands: &FastHashMap<(FuncId, u32), ReturnCand>,
) -> Option<ParamPlan> {
    let shape = cand.shape.as_ref()?.clone();
    let mut field_facts: Vec<Option<EdgeFact>> = vec![None; shape.field_count()];
    for &make_nid in &cand.make_nids {
        let vals = extract_canonical_field_vals(module, make_nid, &shape);
        for (i, &v) in vals.iter().enumerate() {
            let f = module.edge_fact(v).cloned().unwrap_or_default();
            merge_field_fact(&mut field_facts[i], f)?;
        }
    }
    for &prod_key in &cand.forwarded_from {
        for rc in ret_cands.get(&prod_key).as_slice() {
            for (i, f) in rc.field_facts.iter().enumerate() {
                merge_field_fact(&mut field_facts[i], f.clone())?;
            }
        }
    }
    let joined: Vec<EdgeFact> = field_facts
        .into_iter()
        .map(|o| o.unwrap_or_default())
        .collect();
    let mut projs = Vec::with_capacity(cand.projs.len());
    for &(nid, out_vid) in &cand.projs {
        let kind = module.nodes.as_slice()[nid.index()].kind;
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let fidx = projection_field_index(module, kind, ins, ins[0], &shape)?;
        if repr_conflict(joined[fidx].value_repr(), val_repr(module, out_vid)) {
            return None;
        }
        projs.push((nid, out_vid, fidx));
    }
    Some(ParamPlan {
        shape,
        field_facts: joined,
        projs,
    })
}

fn build_sorted_entries(
    param_plans: &FastHashMap<(FuncId, u32), ParamPlan>,
    return_plans: &FastHashMap<(FuncId, u32), ReturnPlan>,
) -> Vec<InterprocSroaEntry> {
    let mut entries = Vec::with_capacity(param_plans.len() + return_plans.len());
    for (&(func, param_index), p) in param_plans {
        entries.push(InterprocSroaEntry {
            func,
            kind: InterprocSroaEntryKind::Param {
                param_index,
                shape: p.shape.clone(),
            },
        });
    }
    for (&(func, result_index), r) in return_plans {
        entries.push(InterprocSroaEntry {
            func,
            kind: InterprocSroaEntryKind::Return {
                result_index,
                shape: r.shape.clone(),
            },
        });
    }
    entries.sort_by_key(|e| match &e.kind {
        InterprocSroaEntryKind::Param { param_index, .. } => (e.func.0, 0u8, *param_index),
        InterprocSroaEntryKind::Return { result_index, .. } => (e.func.0, 1u8, *result_index),
    });
    entries
}
