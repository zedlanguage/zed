//! Deterministic RVSDG ZIR rewriter for [`crate::closure_defunc`].
//!
//! Executes in four phases:
//! 1. Specialize each referenced `NodeKind::Lambda` into a private unboxed `FuncDef`.
//! 2. Forward scalar captures across region boundaries (`Lambda`, invariant `Theta`,
//!    `Gamma`, `ElseHandle`) and materialize `Gamma` extra tag/capture outputs.
//! 3. Rewrite `ApplyTarget::Indirect` sites into `ApplyTarget::Direct` calls or
//!    tagged-switch `Gamma` nodes (`2..=max_switch_tags`).
//! 4. Prune dead closure captures, dead `NodeKind::Lambda`s, and dead pure factory calls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind,
    ValueId, ValueOrigin, ZirModule,
};

use crate::closure_defunc::ClosureDefuncStats;
use crate::closure_defunc::analyze::compute_cryptosafe_regions;
use crate::closure_defunc::clone::{
    alloc_value, emit_default_const, emit_int_const, push_region_pool, push_value_pool,
    specialize_lambda_to_func,
};
use crate::closure_defunc::plan::{
    CapRef, DefuncPlan, DevirtKind, ForwardPlan, GammaExtraPlan, SwitchVariant,
};
use crate::closure_defunc::prune::prune_dead_closures;
use crate::closure_defunc::verify::{ClosureDefuncCertEntry, DevirtMode};
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

/// Output of applying a [`DefuncPlan`] to a [`ZirModule`].
pub(crate) struct RewriteOutput {
    pub(crate) stats: ClosureDefuncStats,
    pub(crate) entries: Vec<ClosureDefuncCertEntry>,
}

/// Applies `plan` to `module` deterministically.
pub(crate) fn apply_closure_defunc(module: &mut ZirModule, plan: &DefuncPlan) -> RewriteOutput {
    let mut stats = ClosureDefuncStats::default();
    let spec_funcs = specialize_all_lambdas(module, plan, &mut stats);

    let mut region_fwd_vals: BTreeMap<RegionId, Vec<ValueId>> = BTreeMap::new();
    let mut gamma_extra_vals: BTreeMap<NodeId, Vec<ValueId>> = BTreeMap::new();

    // Preorder: apply forwards and allocate Gamma extra outputs.
    for &rid in &plan.region_preorder {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if let Some(fwd) = plan.forwards.get(&nid) {
                apply_forward(
                    module,
                    fwd,
                    &mut region_fwd_vals,
                    &gamma_extra_vals,
                    &mut stats,
                );
            }
            if let Some(gplan) = plan.gamma_extras.get(&nid) {
                allocate_gamma_extra_outputs(module, rid, nid, gplan, &mut gamma_extra_vals);
            }
        }
    }

    // Postorder: populate Gamma branch results for allocated extra outputs.
    for (&gamma_nid, gplan) in &plan.gamma_extras {
        populate_gamma_branch_extras(
            module,
            gamma_nid,
            gplan,
            &region_fwd_vals,
            &gamma_extra_vals,
        );
    }

    // Rewrite every Apply(Indirect) site.
    let mut entries = Vec::with_capacity(plan.sites.len());
    for site in &plan.sites {
        match &site.kind {
            DevirtKind::Direct {
                lambda_nid,
                captures,
                ..
            } => {
                if let Some(&spec_fid) = spec_funcs.get(lambda_nid)
                    && let Some(cap_vals) =
                        resolve_caps(captures, &region_fwd_vals, &gamma_extra_vals)
                {
                    rewrite_direct_apply(module, site.apply_nid, spec_fid, &cap_vals);
                    stats.direct_calls_devirtualized += 1;
                    entries.push(ClosureDefuncCertEntry {
                        apply_nid: site.apply_nid,
                        mode: DevirtMode::Direct,
                        source_lambdas: vec![*lambda_nid],
                        specialized_funcs: vec![spec_fid],
                        capture_counts: vec![cap_vals.len() as u32],
                    });
                }
            }
            DevirtKind::Switch {
                gamma_nid,
                tag_extra_idx,
                variants,
            } => {
                if let Some(entry) = rewrite_switch_apply(
                    module,
                    site.region,
                    site.apply_nid,
                    *gamma_nid,
                    *tag_extra_idx,
                    variants,
                    &spec_funcs,
                    &gamma_extra_vals,
                ) {
                    stats.switch_calls_devirtualized += 1;
                    entries.push(entry);
                }
            }
        }
    }

    // Prune dead closure captures, dead Lambdas, and dead factory calls.
    let in_crypto = compute_cryptosafe_regions(module);
    prune_dead_closures(module, &plan.factories, &in_crypto, &mut stats);
    let mut batch = RewriteBatch::new(module, 0);
    if let Ok(compacted) = compact_module(module, &mut batch) {
        *module = compacted;
    }

    RewriteOutput { stats, entries }
}

fn specialize_all_lambdas(
    module: &mut ZirModule,
    plan: &DefuncPlan,
    stats: &mut ClosureDefuncStats,
) -> BTreeMap<NodeId, FuncId> {
    let mut unique: BTreeMap<NodeId, SymId> = BTreeMap::new();
    for site in &plan.sites {
        match &site.kind {
            DevirtKind::Direct {
                lambda_nid,
                owner_name,
                ..
            } => {
                unique.entry(*lambda_nid).or_insert(*owner_name);
            }
            DevirtKind::Switch { variants, .. } => {
                for v in variants {
                    unique.entry(v.lambda_nid).or_insert(v.owner_name);
                }
            }
        }
    }
    let mut out = BTreeMap::new();
    for (lam_nid, owner_name) in unique {
        if let Some(fid) = specialize_lambda_to_func(module, owner_name, lam_nid) {
            out.insert(lam_nid, fid);
            stats.specialized_funcs_created += 1;
        }
    }
    out
}

fn resolve_cap(
    cap: CapRef,
    region_fwd_vals: &BTreeMap<RegionId, Vec<ValueId>>,
    gamma_extra_vals: &BTreeMap<NodeId, Vec<ValueId>>,
) -> Option<ValueId> {
    match cap {
        CapRef::Local(v) => Some(v),
        CapRef::Forwarded(owner_rid, idx) => region_fwd_vals
            .get(&owner_rid)
            .and_then(|v| v.get(idx))
            .copied(),
        CapRef::GammaExtra {
            gamma_nid,
            extra_idx,
        } => gamma_extra_vals
            .get(&gamma_nid)
            .and_then(|v| v.get(extra_idx))
            .copied(),
    }
}

fn resolve_caps(
    caps: &[CapRef],
    region_fwd_vals: &BTreeMap<RegionId, Vec<ValueId>>,
    gamma_extra_vals: &BTreeMap<NodeId, Vec<ValueId>>,
) -> Option<Vec<ValueId>> {
    caps.iter()
        .map(|&c| resolve_cap(c, region_fwd_vals, gamma_extra_vals))
        .collect()
}

fn apply_forward(
    module: &mut ZirModule,
    fwd: &ForwardPlan,
    region_fwd_vals: &mut BTreeMap<RegionId, Vec<ValueId>>,
    gamma_extra_vals: &BTreeMap<NodeId, Vec<ValueId>>,
    stats: &mut ClosureDefuncStats,
) {
    let Some(resolved) = resolve_caps(&fwd.caps, region_fwd_vals, gamma_extra_vals) else {
        return;
    };
    let mut new_in = module.node_inputs(fwd.node).unwrap_or(&[]).to_vec();
    new_in.extend_from_slice(&resolved);
    let in_span = push_value_pool(module, &new_in);
    let _ = module.nodes.get_mut(fwd.node).map(|n| n.inputs = in_span);

    for &crid in &fwd.child_regions {
        let mut added_params = Vec::with_capacity(resolved.len());
        for &cap_vid in &resolved {
            let fact = module.edge_fact(cap_vid).cloned().unwrap_or_default();
            let name = module.values.get(cap_vid).and_then(|d| d.name);
            let idx = module
                .regions
                .get(crid)
                .map_or(0, |r| r.params.len() as u32);
            let pvid = alloc_value(
                module,
                crid,
                ValueOrigin::RegionParam {
                    region: crid,
                    index: idx,
                },
                name,
                fact,
            );
            if let Some(reg) = module.regions.get_mut(crid) {
                reg.params.push(pvid);
                if fwd.is_theta {
                    reg.results.push(pvid);
                }
            }
            added_params.push(pvid);
        }
        region_fwd_vals.insert(crid, added_params);
    }

    if fwd.is_theta {
        let mut new_outs = module.node_outputs(fwd.node).unwrap_or(&[]).to_vec();
        for &cap_vid in &resolved {
            let fact = module.edge_fact(cap_vid).cloned().unwrap_or_default();
            let idx = new_outs.len() as u32;
            let ovid = alloc_value(
                module,
                fwd.parent_region,
                ValueOrigin::NodeOutput {
                    node: fwd.node,
                    index: idx,
                },
                None,
                fact,
            );
            new_outs.push(ovid);
        }
        let out_span = push_value_pool(module, &new_outs);
        let _ = module.nodes.get_mut(fwd.node).map(|n| n.outputs = out_span);
    }
    stats.captures_unboxed += resolved.len();
}

fn allocate_gamma_extra_outputs(
    module: &mut ZirModule,
    rid: RegionId,
    gamma_nid: NodeId,
    gplan: &GammaExtraPlan,
    gamma_extra_vals: &mut BTreeMap<NodeId, Vec<ValueId>>,
) {
    let mut new_outs = module.node_outputs(gamma_nid).unwrap_or(&[]).to_vec();
    let mut added = Vec::with_capacity(gplan.extra_facts.len());
    for fact in &gplan.extra_facts {
        let idx = new_outs.len() as u32;
        let ovid = alloc_value(
            module,
            rid,
            ValueOrigin::NodeOutput {
                node: gamma_nid,
                index: idx,
            },
            None,
            fact.clone(),
        );
        new_outs.push(ovid);
        added.push(ovid);
    }
    let out_span = push_value_pool(module, &new_outs);
    let _ = module
        .nodes
        .get_mut(gamma_nid)
        .map(|n| n.outputs = out_span);
    gamma_extra_vals.insert(gamma_nid, added);
}

fn populate_gamma_branch_extras(
    module: &mut ZirModule,
    gamma_nid: NodeId,
    gplan: &GammaExtraPlan,
    region_fwd_vals: &BTreeMap<RegionId, Vec<ValueId>>,
    gamma_extra_vals: &BTreeMap<NodeId, Vec<ValueId>>,
) {
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(gamma_nid).map(|n| n.kind) else {
        return;
    };
    let br_ids = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let span = module.node_span(gamma_nid).unwrap_or(Span::synthetic());

    for (b_idx, &br_rid) in br_ids.iter().enumerate() {
        let mut to_append = Vec::with_capacity(gplan.extra_facts.len());
        for (e_idx, fact) in gplan.extra_facts.iter().enumerate() {
            let val = if e_idx == 0 && gplan.tag_per_branch.is_some() {
                let tag = gplan
                    .tag_per_branch
                    .as_ref()
                    .and_then(|tags| tags.get(b_idx).copied())
                    .unwrap_or(0);
                emit_int_const(module, br_rid, tag, span)
            } else if let Some(Some(cap_ref)) = gplan
                .branch_values
                .get(b_idx)
                .and_then(|row| row.get(e_idx).copied())
                && let Some(resolved) = resolve_cap(cap_ref, region_fwd_vals, gamma_extra_vals)
            {
                resolved
            } else {
                emit_default_const(module, br_rid, fact, span)
            };
            to_append.push(val);
        }
        let _ = module
            .regions
            .get_mut(br_rid)
            .map(|r| r.results.extend_from_slice(&to_append));
    }
}

fn rewrite_direct_apply(
    module: &mut ZirModule,
    apply_nid: NodeId,
    spec_fid: FuncId,
    cap_vals: &[ValueId],
) {
    let old_in = module.node_inputs(apply_nid).unwrap_or(&[]).to_vec();
    let mut new_in = Vec::with_capacity(old_in.len().saturating_sub(1) + cap_vals.len());
    if old_in.len() > 1 {
        new_in.extend_from_slice(&old_in[1..]);
    }
    new_in.extend_from_slice(cap_vals);
    let in_span = push_value_pool(module, &new_in);
    let _ = module.nodes.get_mut(apply_nid).map(|n| {
        n.kind = NodeKind::Apply {
            target: ApplyTarget::Direct(spec_fid),
        };
        n.inputs = in_span;
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "tagged switch rewrite replaces Indirect Apply with K-branch Gamma calling specialized FuncDefs"
)]
fn rewrite_switch_apply(
    module: &mut ZirModule,
    _rid: RegionId,
    apply_nid: NodeId,
    gamma_nid: NodeId,
    tag_extra_idx: usize,
    variants: &[SwitchVariant],
    spec_funcs: &BTreeMap<NodeId, FuncId>,
    gamma_extra_vals: &BTreeMap<NodeId, Vec<ValueId>>,
) -> Option<ClosureDefuncCertEntry> {
    let extras = gamma_extra_vals.get(&gamma_nid)?;
    let tag_vid = *extras.get(tag_extra_idx)?;
    let old_in = module.node_inputs(apply_nid).unwrap_or(&[]).to_vec();
    let old_out = module.node_outputs(apply_nid).unwrap_or(&[]).to_vec();
    let call_args = old_in.get(1..).unwrap_or(&[]).to_vec();
    let out_facts: Vec<EdgeFact> = old_out
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let span = module.node_span(apply_nid).unwrap_or(Span::synthetic());

    // Forwarded inputs to switch Gamma: [call_args..., all_needed_extra_caps...].
    let mut fwd_vals = call_args.clone();
    let mut extra_to_fwd_pos: BTreeMap<usize, usize> = BTreeMap::new();
    for v in variants {
        for &eidx in &v.capture_extra_indices {
            if let std::collections::btree_map::Entry::Vacant(ent) = extra_to_fwd_pos.entry(eidx) {
                let pos = fwd_vals.len();
                fwd_vals.push(*extras.get(eidx)?);
                ent.insert(pos);
            }
        }
    }

    let mut br_rids = Vec::with_capacity(variants.len());
    let mut source_lambdas = Vec::with_capacity(variants.len());
    let mut specialized_funcs = Vec::with_capacity(variants.len());
    let mut capture_counts = Vec::with_capacity(variants.len());

    for v in variants {
        let spec_fid = *spec_funcs.get(&v.lambda_nid)?;
        let br_rid = module.regions.push(Region {
            kind: RegionKind::GammaBranch,
            params: Vec::with_capacity(fwd_vals.len()),
            nodes: Vec::with_capacity(1),
            results: Vec::with_capacity(out_facts.len()),
        });
        let mut br_params = Vec::with_capacity(fwd_vals.len());
        for (p_idx, &fv) in fwd_vals.iter().enumerate() {
            let fact = module.edge_fact(fv).cloned().unwrap_or_default();
            let pv = alloc_value(
                module,
                br_rid,
                ValueOrigin::RegionParam {
                    region: br_rid,
                    index: p_idx as u32,
                },
                None,
                fact,
            );
            br_params.push(pv);
        }
        let mut direct_in = Vec::with_capacity(call_args.len() + v.capture_extra_indices.len());
        direct_in.extend_from_slice(&br_params[..call_args.len()]);
        for &eidx in &v.capture_extra_indices {
            let fpos = *extra_to_fwd_pos.get(&eidx)?;
            direct_in.push(br_params[fpos]);
        }
        let in_span = push_value_pool(module, &direct_in);
        let call_nid = module.nodes.push(Node {
            region: br_rid,
            kind: NodeKind::Apply {
                target: ApplyTarget::Direct(spec_fid),
            },
            inputs: in_span,
            outputs: IdSpan::EMPTY,
        });
        module.node_spans.push(span);
        let mut call_outs = Vec::with_capacity(out_facts.len());
        for (o_idx, ofact) in out_facts.iter().enumerate() {
            let ov = alloc_value(
                module,
                br_rid,
                ValueOrigin::NodeOutput {
                    node: call_nid,
                    index: o_idx as u32,
                },
                None,
                ofact.clone(),
            );
            call_outs.push(ov);
        }
        let out_span = push_value_pool(module, &call_outs);
        if let Some(cn) = module.nodes.get_mut(call_nid) {
            cn.outputs = out_span;
        }
        if let Some(reg) = module.regions.get_mut(br_rid) {
            reg.params = br_params;
            reg.nodes.push(call_nid);
            reg.results = call_outs;
        }
        br_rids.push(br_rid);
        source_lambdas.push(v.lambda_nid);
        specialized_funcs.push(spec_fid);
        capture_counts.push(v.capture_extra_indices.len() as u32);
    }

    let br_span = push_region_pool(module, &br_rids);
    let mut gamma_in = Vec::with_capacity(1 + fwd_vals.len());
    gamma_in.push(tag_vid);
    gamma_in.extend_from_slice(&fwd_vals);
    let in_span = push_value_pool(module, &gamma_in);
    let _ = module.nodes.get_mut(apply_nid).map(|n| {
        n.kind = NodeKind::Gamma { branches: br_span };
        n.inputs = in_span;
    });

    Some(ClosureDefuncCertEntry {
        apply_nid,
        mode: DevirtMode::Switch(variants.len() as u8),
        source_lambdas,
        specialized_funcs,
        capture_counts,
    })
}
