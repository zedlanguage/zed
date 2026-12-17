//! Single-pass `O(V + E)` batch RVSDG ZIR rewriter for UMP-3A inter-procedural
//! SROA (`param` and `return` aggregate explosion + dead allocation cleanup).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, FuncId, IdSpan, NodeId, NodeKind, RegionId, ValueDef,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::InterprocSroaStats;
use super::analyze::InterprocSroaPlan;
use super::multiret::expand_return_source;
use super::scan::extract_canonical_field_vals;

fn push_value_pool(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(vals.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(vals);
    IdSpan::new(start, len)
}

fn alloc_value(
    module: &mut ZirModule,
    region: RegionId,
    origin: ValueOrigin,
    fact: EdgeFact,
) -> ValueId {
    let vid = module.values.push(ValueDef {
        origin,
        region,
        name: None,
    });
    module.edge_facts.push(fact);
    vid
}

fn set_origin(module: &mut ZirModule, vid: ValueId, origin: ValueOrigin) {
    for def in module.values.get_mut(vid).as_mut_slice() {
        def.origin = origin;
    }
}

fn set_fact(module: &mut ZirModule, vid: ValueId, fact: EdgeFact) {
    module.edge_facts[vid.index()] = fact;
}

pub(crate) fn apply_interproc_sroa(
    module: &mut ZirModule,
    plan: &InterprocSroaPlan,
) -> InterprocSroaStats {
    let mut stats = InterprocSroaStats::default();
    let mut param_scalars: FastHashMap<(FuncId, u32), Vec<ValueId>> = FastHashMap::default();
    let mut maybe_dead_makes: Vec<NodeId> = Vec::new();
    let mut dead_projs: Vec<NodeId> = Vec::new();
    let mut val_remap: FastHashMap<ValueId, ValueId> = FastHashMap::default();

    expand_func_params(module, plan, &mut param_scalars, &mut stats);
    expand_func_returns(module, plan, &mut maybe_dead_makes, &mut stats);
    let expanded_call_res = expand_return_call_outputs(module, plan);
    rewrite_param_call_inputs(
        module,
        plan,
        &expanded_call_res,
        &mut maybe_dead_makes,
        &mut stats,
    );
    collect_projection_remaps(
        plan,
        &param_scalars,
        &expanded_call_res,
        &mut val_remap,
        &mut dead_projs,
        &mut stats,
    );
    apply_remaps_and_neutralize(
        module,
        &val_remap,
        &dead_projs,
        &maybe_dead_makes,
        &mut stats,
    );
    stats
}

fn expand_func_params(
    module: &mut ZirModule,
    plan: &InterprocSroaPlan,
    param_scalars: &mut FastHashMap<(FuncId, u32), Vec<ValueId>>,
    stats: &mut InterprocSroaStats,
) {
    let funcs_with_params: FastHashSet<FuncId> = plan.param_plans.keys().map(|&(f, _)| f).collect();
    for fid in funcs_with_params {
        for &body_rid in module.funcs.get(fid).map(|f| f.body).as_slice() {
            let old_params = module
                .regions
                .get(body_rid)
                .map_or_else(Vec::new, |r| r.params.clone());
            let mut new_params = Vec::with_capacity(old_params.len());
            let mut new_offsets = vec![0u32; old_params.len()];
            for (old_idx, &orig_vid) in old_params.iter().enumerate() {
                let slot = u32::try_from(old_idx).unwrap_or(u32::MAX);
                new_offsets[old_idx] = u32::try_from(new_params.len()).unwrap_or(u32::MAX);
                if let Some(pp) = plan.param_plans.get(&(fid, slot)) {
                    let mut scalars = Vec::with_capacity(pp.field_facts.len());
                    for (k, fact) in pp.field_facts.iter().enumerate() {
                        let pos = u32::try_from(new_params.len()).unwrap_or(u32::MAX);
                        let origin = ValueOrigin::RegionParam {
                            region: body_rid,
                            index: pos,
                        };
                        let vid = if k == 0 {
                            set_origin(module, orig_vid, origin);
                            set_fact(module, orig_vid, fact.clone());
                            orig_vid
                        } else {
                            alloc_value(module, body_rid, origin, fact.clone())
                        };
                        new_params.push(vid);
                        scalars.push(vid);
                    }
                    param_scalars.insert((fid, slot), scalars);
                    stats.params_scalarized += 1;
                } else {
                    let pos = u32::try_from(new_params.len()).unwrap_or(u32::MAX);
                    set_origin(
                        module,
                        orig_vid,
                        ValueOrigin::RegionParam {
                            region: body_rid,
                            index: pos,
                        },
                    );
                    new_params.push(orig_vid);
                }
            }
            let mut body_nodes = Vec::new();
            for reg in module.regions.get_mut(body_rid).as_mut_slice() {
                reg.params = new_params.clone();
                body_nodes.clone_from(&reg.nodes);
            }
            for nid in body_nodes {
                if let Some(node) = module.nodes.get_mut(nid)
                    && let NodeKind::LoadParam { index } = &mut node.kind
                {
                    *index = new_offsets[*index as usize];
                }
            }
        }
    }
}

fn expand_func_returns(
    module: &mut ZirModule,
    plan: &InterprocSroaPlan,
    maybe_dead_makes: &mut Vec<NodeId>,
    stats: &mut InterprocSroaStats,
) {
    let funcs_with_rets: FastHashSet<FuncId> = plan.return_plans.keys().map(|&(f, _)| f).collect();
    for fid in funcs_with_rets {
        for &body_rid in module.funcs.get(fid).map(|f| f.body).as_slice() {
            let old_results = module
                .regions
                .get(body_rid)
                .map_or_else(Vec::new, |r| r.results.clone());
            let mut new_results = Vec::with_capacity(old_results.len());
            for (old_idx, &orig_res) in old_results.iter().enumerate() {
                let slot = u32::try_from(old_idx).unwrap_or(u32::MAX);
                if let Some(rp) = plan.return_plans.get(&(fid, slot)) {
                    let expanded =
                        expand_return_source(module, &rp.source, &rp.field_facts, maybe_dead_makes);
                    new_results.extend(expanded);
                    stats.returns_scalarized += 1;
                } else {
                    new_results.push(orig_res);
                }
            }
            let mut body_nodes = Vec::new();
            for reg in module.regions.get_mut(body_rid).as_mut_slice() {
                reg.results = new_results.clone();
                body_nodes.clone_from(&reg.nodes);
            }
            for nid in body_nodes {
                if matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Return)
                ) {
                    let span = push_value_pool(module, &new_results);
                    for node in module.nodes.get_mut(nid).as_mut_slice() {
                        node.inputs = span;
                    }
                }
            }
        }
    }
}

fn expand_return_call_outputs(
    module: &mut ZirModule,
    plan: &InterprocSroaPlan,
) -> FastHashMap<(NodeId, u32), Vec<ValueId>> {
    let mut expanded = FastHashMap::default();
    let funcs_with_rets: FastHashSet<FuncId> = plan.return_plans.keys().map(|&(f, _)| f).collect();
    for fid in funcs_with_rets {
        for &call_nid in &plan.calls_to[fid.index()] {
            for &call_rid in module.nodes.get(call_nid).map(|n| n.region).as_slice() {
                let old_outs = module
                    .node_outputs(call_nid)
                    .map_or_else(Vec::new, <[ValueId]>::to_vec);
                let mut new_outs = Vec::with_capacity(old_outs.len());
                for (old_idx, &orig_out) in old_outs.iter().enumerate() {
                    let slot = u32::try_from(old_idx).unwrap_or(u32::MAX);
                    if let Some(rp) = plan.return_plans.get(&(fid, slot)) {
                        let mut vids = Vec::with_capacity(rp.field_facts.len());
                        for (k, fact) in rp.field_facts.iter().enumerate() {
                            let pos = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
                            let origin = ValueOrigin::NodeOutput {
                                node: call_nid,
                                index: pos,
                            };
                            let vid = if k == 0 {
                                set_origin(module, orig_out, origin);
                                set_fact(module, orig_out, fact.clone());
                                orig_out
                            } else {
                                alloc_value(module, call_rid, origin, fact.clone())
                            };
                            new_outs.push(vid);
                            vids.push(vid);
                        }
                        expanded.insert((call_nid, slot), vids);
                    } else {
                        let pos = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
                        set_origin(
                            module,
                            orig_out,
                            ValueOrigin::NodeOutput {
                                node: call_nid,
                                index: pos,
                            },
                        );
                        new_outs.push(orig_out);
                    }
                }
                let out_span = push_value_pool(module, &new_outs);
                for node in module.nodes.get_mut(call_nid).as_mut_slice() {
                    node.outputs = out_span;
                }
            }
        }
    }
    expanded
}

fn rewrite_param_call_inputs(
    module: &mut ZirModule,
    plan: &InterprocSroaPlan,
    expanded_call_res: &FastHashMap<(NodeId, u32), Vec<ValueId>>,
    maybe_dead_makes: &mut Vec<NodeId>,
    stats: &mut InterprocSroaStats,
) {
    let mut touched_calls = FastHashSet::default();
    let funcs_with_rets: FastHashSet<FuncId> = plan.return_plans.keys().map(|&(f, _)| f).collect();
    for fid in funcs_with_rets {
        for &call_nid in &plan.calls_to[fid.index()] {
            touched_calls.insert(call_nid);
        }
    }
    let funcs_with_params: FastHashSet<FuncId> = plan.param_plans.keys().map(|&(f, _)| f).collect();
    for fid in funcs_with_params {
        for &call_nid in &plan.calls_to[fid.index()] {
            touched_calls.insert(call_nid);
            let old_ins = module
                .node_inputs(call_nid)
                .map_or_else(Vec::new, <[ValueId]>::to_vec);
            let mut new_ins = Vec::with_capacity(old_ins.len());
            for (old_idx, &arg_vid) in old_ins.iter().enumerate() {
                let slot = u32::try_from(old_idx).unwrap_or(u32::MAX);
                if let Some(pp) = plan.param_plans.get(&(fid, slot)) {
                    if let Some(ValueOrigin::NodeOutput {
                        node: src_nid,
                        index: out_idx,
                    }) = module.values.get(arg_vid).map(|d| d.origin)
                    {
                        if matches!(
                            module.nodes.get(src_nid).map(|n| n.kind),
                            Some(NodeKind::Apply {
                                target: ApplyTarget::Direct(_)
                            })
                        ) && let Some(forwarded) = expanded_call_res.get(&(src_nid, out_idx))
                        {
                            new_ins.extend_from_slice(forwarded);
                        } else {
                            let fields = extract_canonical_field_vals(module, src_nid, &pp.shape);
                            new_ins.extend_from_slice(&fields);
                            maybe_dead_makes.push(src_nid);
                        }
                    }
                } else {
                    new_ins.push(arg_vid);
                }
            }
            let in_span = push_value_pool(module, &new_ins);
            for node in module.nodes.get_mut(call_nid).as_mut_slice() {
                node.inputs = in_span;
            }
        }
    }
    stats.call_sites_rewritten = touched_calls.len();
}

fn collect_projection_remaps(
    plan: &InterprocSroaPlan,
    param_scalars: &FastHashMap<(FuncId, u32), Vec<ValueId>>,
    expanded_call_res: &FastHashMap<(NodeId, u32), Vec<ValueId>>,
    val_remap: &mut FastHashMap<ValueId, ValueId>,
    dead_projs: &mut Vec<NodeId>,
    stats: &mut InterprocSroaStats,
) {
    for (key, pp) in &plan.param_plans {
        let scalars = &param_scalars[key];
        for &(proj_nid, out_vid, fidx) in &pp.projs {
            val_remap.insert(out_vid, scalars[fidx]);
            dead_projs.push(proj_nid);
            stats.projections_folded += 1;
        }
    }
    for (&(_, slot), rp) in &plan.return_plans {
        for (&call_nid, projs) in &rp.call_projs {
            let scalars = &expanded_call_res[&(call_nid, slot)];
            for &(proj_nid, out_vid, fidx) in projs {
                val_remap.insert(out_vid, scalars[fidx]);
                dead_projs.push(proj_nid);
                stats.projections_folded += 1;
            }
        }
    }
}

fn resolve_remap(val_remap: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..8 {
        if let Some(&next) = val_remap.get(&v)
            && next != v
        {
            v = next;
        } else {
            break;
        }
    }
    v
}

fn apply_remaps_and_neutralize(
    module: &mut ZirModule,
    val_remap: &FastHashMap<ValueId, ValueId>,
    dead_projs: &[NodeId],
    maybe_dead_makes: &[NodeId],
    stats: &mut InterprocSroaStats,
) {
    let unit_cid = module.consts.push(ConstVal::Unit);
    for &proj_nid in dead_projs {
        neutralize_node(module, proj_nid, unit_cid);
    }
    for (_, reg) in module.regions.iter_enumerated_mut() {
        for rv in &mut reg.results {
            *rv = resolve_remap(val_remap, *rv);
        }
    }
    let n_nodes = module.nodes.len();
    for idx in 0..n_nodes {
        let nid = NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        for range in module
            .nodes
            .get(nid)
            .and_then(|n| n.inputs.checked_range(module.value_pool.len()))
            .as_slice()
        {
            for slot in &mut module.value_pool[range.clone()] {
                *slot = resolve_remap(val_remap, *slot);
            }
        }
    }
    let mut use_counts = vec![0usize; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            use_counts[rv.index()] += 1;
        }
        for &nid in &reg.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                use_counts[iv.index()] += 1;
            }
        }
    }
    let mut seen_makes = FastHashSet::default();
    for &make_nid in maybe_dead_makes {
        if seen_makes.insert(make_nid)
            && let Some(&[out_vid]) = module.node_outputs(make_nid)
            && use_counts[out_vid.index()] == 0
        {
            neutralize_node(module, make_nid, unit_cid);
            stats.allocations_eliminated += 1;
        }
    }
}

fn neutralize_node(module: &mut ZirModule, nid: NodeId, unit_cid: ConstId) {
    let outs: Vec<ValueId> = module
        .node_outputs(nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    for node in module.nodes.get_mut(nid).as_mut_slice() {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::EMPTY;
    }
    for vid in outs {
        module.edge_facts[vid.index()] = EdgeFact::typed(ZirType::Unit);
    }
}
