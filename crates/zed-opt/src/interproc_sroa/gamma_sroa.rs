//! `O(V + E)` `Gamma` Capture & Output Record SROA.
//!
//! Scalar-replaces `Gamma` record captures (`RecordMake`/`RecordWith` chains
//! entering a `Gamma`) and `Gamma` record outputs (whose branches yield
//! `RecordMake`/`RecordWith` chains or scalarized captures and whose callers
//! only project fields via `RecordGet`). Eliminates pre-loop and post-loop
//! `RecordMake` allocations around `Gamma`-guarded `Theta` loops.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::InterprocSroaStats;
use super::record_emit::{
    alloc_node_out_scalars, alloc_region_param_scalars, finalize_record_sroa, push_pool,
};
use super::record_util::{
    RecordExpr, collect_only_record_gets, decompose_record_chain_only, extract_record_shape,
    materialize_record_expr, merge_expr_facts,
};
use super::scan::{ModuleScan, ValUse};

struct GammaCapPlan {
    cap_idx: usize,
    fields: Vec<SymId>,
    field_facts: Vec<EdgeFact>,
    init_expr: RecordExpr,
    branch_projs: Vec<Vec<(NodeId, ValueId, usize)>>,
}

type GammaOutBranches = (Vec<(Option<usize>, RecordExpr)>, Vec<EdgeFact>);

struct GammaOutPlan {
    out_slot: usize,
    field_facts: Vec<EdgeFact>,
    branch_exprs: Vec<(Option<usize>, RecordExpr)>,
    post_projs: Vec<(NodeId, ValueId, usize)>,
}

/// Runs one `O(V + E)` pass of `Gamma` capture/output `Record` SROA.
pub(crate) fn sroa_gamma_records(
    module: &mut ZirModule,
    scan: &ModuleScan,
    stats: &mut InterprocSroaStats,
) -> bool {
    let mut gammas = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        if scan.in_crypto[rid.index()] {
            continue;
        }
        for &nid in &reg.nodes {
            if let NodeKind::Gamma { branches } = module.nodes.as_slice()[nid.index()].kind {
                let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
                if !brs.is_empty() && brs.iter().all(|b| !scan.in_crypto[b.index()]) {
                    gammas.push((rid, nid, brs));
                }
            }
        }
    }
    let mut changed = false;
    let mut val_remap: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_projs: Vec<NodeId> = Vec::new();
    let mut maybe_dead: Vec<NodeId> = Vec::new();
    for (parent_rid, gamma_nid, brs) in gammas {
        let (cap_plans, out_plans) = analyze_gamma(module, scan, parent_rid, gamma_nid, &brs);
        if cap_plans.is_empty() && out_plans.is_empty() {
            continue;
        }
        let br_cap_scalars = rewrite_gamma_caps(
            module,
            gamma_nid,
            &brs,
            &cap_plans,
            &mut val_remap,
            &mut dead_projs,
            &mut maybe_dead,
            stats,
        );
        rewrite_gamma_outs(
            module,
            parent_rid,
            gamma_nid,
            &brs,
            &out_plans,
            &br_cap_scalars,
            &mut val_remap,
            &mut dead_projs,
            &mut maybe_dead,
            stats,
        );
        changed = true;
    }
    if changed {
        finalize_record_sroa(module, &val_remap, &dead_projs, &maybe_dead, stats);
    }
    changed
}

fn analyze_gamma(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    brs: &[RegionId],
) -> (Vec<GammaCapPlan>, Vec<GammaOutPlan>) {
    let ins = module.node_inputs(gamma_nid).unwrap_or(&[]);
    let outs = module.node_outputs(gamma_nid).unwrap_or(&[]);
    if ins.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let n_caps = ins.len() - 1;
    if brs.iter().any(|&b| {
        let r = &module.regions.as_slice()[b.index()];
        r.params.len() != n_caps || r.results.len() != outs.len()
    }) {
        return (Vec::new(), Vec::new());
    }
    let (candidate_caps, cap_out_deps) =
        collect_candidate_caps(module, scan, parent_rid, &ins[1..], brs);
    let (mut out_plans, expanded_outs) =
        collect_gamma_outs(module, scan, parent_rid, outs, brs, &candidate_caps);

    let mut cap_plans: Vec<GammaCapPlan> = candidate_caps
        .into_values()
        .filter(|cp| {
            cap_out_deps
                .get(&cp.cap_idx)
                .is_some_and(|deps| deps.iter().all(|o| expanded_outs.contains(o)))
        })
        .collect();
    cap_plans.sort_by_key(|cp| cp.cap_idx);
    let kept_caps: FastHashSet<usize> = cap_plans.iter().map(|cp| cp.cap_idx).collect();
    out_plans.retain(|op| {
        op.branch_exprs
            .iter()
            .all(|(cap_opt, _)| cap_opt.is_none_or(|c| kept_caps.contains(&c)))
    });
    (cap_plans, out_plans)
}

fn collect_candidate_caps(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    caps: &[ValueId],
    brs: &[RegionId],
) -> (
    FastHashMap<usize, GammaCapPlan>,
    FastHashMap<usize, Vec<usize>>,
) {
    let mut candidate_caps = FastHashMap::default();
    let mut cap_out_deps = FastHashMap::default();
    for (cap_idx, &cap_vid) in caps.iter().enumerate() {
        let Some((fields, base_facts)) = extract_record_shape(module, cap_vid) else {
            continue;
        };
        let Some(init_expr) =
            decompose_record_chain_only(module, parent_rid, cap_vid, &fields, None, 0)
        else {
            continue;
        };
        let mut fact_slots: Vec<Option<EdgeFact>> = base_facts.into_iter().map(Some).collect();
        if merge_expr_facts(module, &init_expr, &mut fact_slots).is_none() {
            continue;
        }
        let field_facts = fact_slots
            .into_iter()
            .map(Option::unwrap_or_default)
            .collect();
        if let Some((branch_projs, dep_outs)) =
            check_gamma_cap_uses(module, scan, brs, cap_idx, &fields)
        {
            candidate_caps.insert(
                cap_idx,
                GammaCapPlan {
                    cap_idx,
                    fields,
                    field_facts,
                    init_expr,
                    branch_projs,
                },
            );
            cap_out_deps.insert(cap_idx, dep_outs);
        }
    }
    (candidate_caps, cap_out_deps)
}

fn collect_gamma_outs(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    outs: &[ValueId],
    brs: &[RegionId],
    candidate_caps: &FastHashMap<usize, GammaCapPlan>,
) -> (Vec<GammaOutPlan>, FastHashSet<usize>) {
    let mut out_plans = Vec::new();
    let mut expanded_outs = FastHashSet::default();
    for (out_slot, &out_vid) in outs.iter().enumerate() {
        let Some((fields, base_facts)) = extract_record_shape(module, out_vid) else {
            continue;
        };
        let Some(post_projs) = collect_only_record_gets(module, scan, parent_rid, out_vid, &fields)
        else {
            continue;
        };
        if let Some((branch_exprs, field_facts)) =
            analyze_gamma_out_branches(module, brs, out_slot, &fields, &base_facts, candidate_caps)
        {
            expanded_outs.insert(out_slot);
            out_plans.push(GammaOutPlan {
                out_slot,
                field_facts,
                branch_exprs,
                post_projs,
            });
        }
    }
    (out_plans, expanded_outs)
}

#[expect(
    clippy::type_complexity,
    reason = "returns per-branch projection lists alongside output-slot dependencies"
)]
fn check_gamma_cap_uses(
    module: &ZirModule,
    scan: &ModuleScan,
    brs: &[RegionId],
    cap_idx: usize,
    fields: &[SymId],
) -> Option<(Vec<Vec<(NodeId, ValueId, usize)>>, Vec<usize>)> {
    let mut branch_projs = Vec::with_capacity(brs.len());
    let mut dep_outs = Vec::new();
    for &br in brs {
        let reg = &module.regions.as_slice()[br.index()];
        let pv = reg.params[cap_idx];
        let mut projs = Vec::new();
        for use_site in &scan.val_uses[pv.index()] {
            match *use_site {
                ValUse::RegionResult => {
                    for (ridx, &rv) in reg.results.iter().enumerate() {
                        if rv == pv && !dep_outs.contains(&ridx) {
                            dep_outs.push(ridx);
                        }
                    }
                }
                ValUse::NodeInput {
                    region,
                    node,
                    input_idx,
                } => {
                    if region != br {
                        return None;
                    }
                    match module.nodes.as_slice()[node.index()].kind {
                        NodeKind::Prim(PrimOp::RecordGet(sym)) if input_idx == 0 => {
                            let fidx = fields.binary_search(&sym).ok()?;
                            let out_vid = module.node_outputs(node)?[0];
                            projs.push((node, out_vid, fidx));
                        }
                        NodeKind::Prim(PrimOp::RecordWith(sym)) if input_idx == 0 => {
                            fields.binary_search(&sym).ok()?;
                        }
                        _ => return None,
                    }
                }
            }
        }
        branch_projs.push(projs);
    }
    Some((branch_projs, dep_outs))
}

fn analyze_gamma_out_branches(
    module: &ZirModule,
    brs: &[RegionId],
    out_slot: usize,
    fields: &[SymId],
    base_facts: &[EdgeFact],
    candidate_caps: &FastHashMap<usize, GammaCapPlan>,
) -> Option<GammaOutBranches> {
    let mut fact_slots: Vec<Option<EdgeFact>> = base_facts.iter().cloned().map(Some).collect();
    let mut branch_exprs = Vec::with_capacity(brs.len());
    for &br in brs {
        let reg = &module.regions.as_slice()[br.index()];
        let rv = reg.results[out_slot];
        if let Some(expr) = decompose_record_chain_only(module, br, rv, fields, None, 0) {
            merge_expr_facts(module, &expr, &mut fact_slots)?;
            branch_exprs.push((None, expr));
            continue;
        }
        let mut matched = None;
        for (&cap_idx, cp) in candidate_caps {
            if cp.fields == fields
                && let Some(expr) = decompose_record_chain_only(
                    module,
                    br,
                    rv,
                    fields,
                    Some(reg.params[cap_idx]),
                    0,
                )
            {
                merge_expr_facts(module, &expr, &mut fact_slots)?;
                matched = Some((Some(cap_idx), expr));
                break;
            }
        }
        branch_exprs.push(matched?);
    }
    let facts = fact_slots
        .into_iter()
        .map(Option::unwrap_or_default)
        .collect();
    Some((branch_exprs, facts))
}

#[expect(
    clippy::too_many_arguments,
    reason = "Gamma capture rewriter threads remap, dead lists, and stats"
)]
fn rewrite_gamma_caps(
    module: &mut ZirModule,
    gamma_nid: NodeId,
    brs: &[RegionId],
    cap_plans: &[GammaCapPlan],
    val_remap: &mut FastHashMap<ValueId, ValueId>,
    dead_projs: &mut Vec<NodeId>,
    maybe_dead: &mut Vec<NodeId>,
    stats: &mut InterprocSroaStats,
) -> Vec<FastHashMap<usize, Vec<ValueId>>> {
    let mut br_cap_scalars: Vec<FastHashMap<usize, Vec<ValueId>>> =
        vec![FastHashMap::default(); brs.len()];
    if cap_plans.is_empty() {
        return br_cap_scalars;
    }
    let cap_map: FastHashMap<usize, &GammaCapPlan> =
        cap_plans.iter().map(|c| (c.cap_idx, c)).collect();
    let old_ins = module
        .node_inputs(gamma_nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    let mut new_ins = vec![old_ins[0]];
    for (cap_idx, &cap_vid) in old_ins[1..].iter().enumerate() {
        if let Some(&cp) = cap_map.get(&cap_idx) {
            let scalars =
                materialize_record_expr(module, &cp.init_expr, &[], &cp.field_facts, maybe_dead);
            new_ins.extend_from_slice(&scalars);
        } else {
            new_ins.push(cap_vid);
        }
    }
    let in_span = push_pool(module, &new_ins);
    if let Some(node) = module.nodes.get_mut(gamma_nid) {
        node.inputs = in_span;
    }
    for (bidx, &br) in brs.iter().enumerate() {
        let old_params = module.regions.as_slice()[br.index()].params.clone();
        let mut new_params = Vec::with_capacity(old_params.len());
        for (cap_idx, &pv) in old_params.iter().enumerate() {
            if let Some(&cp) = cap_map.get(&cap_idx) {
                let pscalars =
                    alloc_region_param_scalars(module, br, pv, new_params.len(), &cp.field_facts);
                for &(pnid, out_vid, fidx) in &cp.branch_projs[bidx] {
                    val_remap.insert(out_vid, pscalars[fidx]);
                    dead_projs.push(pnid);
                    stats.projections_folded += 1;
                }
                new_params.extend_from_slice(&pscalars);
                br_cap_scalars[bidx].insert(cap_idx, pscalars);
            } else {
                let pos = u32::try_from(new_params.len()).unwrap_or(u32::MAX);
                if let Some(def) = module.values.get_mut(pv) {
                    def.origin = ValueOrigin::RegionParam {
                        region: br,
                        index: pos,
                    };
                }
                new_params.push(pv);
            }
        }
        if let Some(reg) = module.regions.get_mut(br) {
            reg.params = new_params;
        }
    }
    br_cap_scalars
}

#[expect(
    clippy::too_many_arguments,
    reason = "Gamma output rewriter threads capture scalars, remap, dead lists, and stats"
)]
fn rewrite_gamma_outs(
    module: &mut ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    brs: &[RegionId],
    out_plans: &[GammaOutPlan],
    br_cap_scalars: &[FastHashMap<usize, Vec<ValueId>>],
    val_remap: &mut FastHashMap<ValueId, ValueId>,
    dead_projs: &mut Vec<NodeId>,
    maybe_dead: &mut Vec<NodeId>,
    stats: &mut InterprocSroaStats,
) {
    if out_plans.is_empty() {
        return;
    }
    let out_map: FastHashMap<usize, &GammaOutPlan> =
        out_plans.iter().map(|o| (o.out_slot, o)).collect();
    for (bidx, &br) in brs.iter().enumerate() {
        let old_res = module.regions.as_slice()[br.index()].results.clone();
        let mut new_res = Vec::with_capacity(old_res.len());
        for (slot, &rv) in old_res.iter().enumerate() {
            if let Some(&op) = out_map.get(&slot) {
                let (cap_opt, ref expr) = op.branch_exprs[bidx];
                let known = cap_opt
                    .and_then(|c| br_cap_scalars[bidx].get(&c))
                    .map_or(&[][..], Vec::as_slice);
                let scalars =
                    materialize_record_expr(module, expr, known, &op.field_facts, maybe_dead);
                new_res.extend_from_slice(&scalars);
            } else {
                new_res.push(rv);
            }
        }
        if let Some(reg) = module.regions.get_mut(br) {
            reg.results = new_res;
        }
    }
    let old_outs = module
        .node_outputs(gamma_nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    let mut new_outs = Vec::with_capacity(old_outs.len());
    for (slot, &ov) in old_outs.iter().enumerate() {
        if let Some(&op) = out_map.get(&slot) {
            let oscalars = alloc_node_out_scalars(
                module,
                parent_rid,
                gamma_nid,
                Some(ov),
                new_outs.len(),
                &op.field_facts,
            );
            for &(pnid, out_vid, fidx) in &op.post_projs {
                val_remap.insert(out_vid, oscalars[fidx]);
                dead_projs.push(pnid);
                stats.projections_folded += 1;
            }
            new_outs.extend_from_slice(&oscalars);
        } else {
            let pos = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
            if let Some(def) = module.values.get_mut(ov) {
                def.origin = ValueOrigin::NodeOutput {
                    node: gamma_nid,
                    index: pos,
                };
            }
            new_outs.push(ov);
        }
    }
    let out_span = push_pool(module, &new_outs);
    if let Some(node) = module.nodes.get_mut(gamma_nid) {
        node.outputs = out_span;
    }
}
