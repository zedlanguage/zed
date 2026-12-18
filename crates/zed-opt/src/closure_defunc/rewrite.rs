//! Deterministic RVSDG ZIR rewriter for [`crate::closure_defunc`].
//!
//! Executes in four phases:
//! 1. Specialize each referenced `NodeKind::Lambda` into a private unboxed `FuncDef`,
//!    and allocate scalar capture parameters on monomorphic private higher-order helpers.
//! 2. Forward scalar captures across region boundaries (`Lambda`, invariant `Theta`,
//!    `Gamma`, `ElseHandle`), materialize `Gamma` extra tag/capture outputs, and patch
//!    direct calls to specialized higher-order helpers.
//! 3. Rewrite `ApplyTarget::Indirect` sites into `ApplyTarget::Direct` calls or
//!    tagged-switch `Gamma` nodes (`2..=max_switch_tags`).
//! 4. Prune dead closure captures, dead helper closure params, dead `NodeKind::Lambda`s,
//!    and dead pure factory calls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::closure_defunc::ClosureDefuncStats;
use crate::closure_defunc::analyze::compute_cryptosafe_regions;
use crate::closure_defunc::clone::{
    alloc_value, emit_default_const, emit_int_const, push_value_pool, specialize_lambda_to_func,
};
use crate::closure_defunc::plan::{
    CapRef, DefuncPlan, DevirtKind, ForwardPlan, GammaExtraPlan, HelperSpecPlan,
};
use crate::closure_defunc::prune::prune_dead_closures;
use crate::closure_defunc::rewrite_apply::{rewrite_direct_apply, rewrite_switch_apply};
use crate::closure_defunc::verify::{ClosureDefuncCertEntry, DevirtMode};
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

/// Output of applying a [`DefuncPlan`] to a [`ZirModule`].
pub(crate) struct RewriteOutput {
    pub(crate) stats: ClosureDefuncStats,
    pub(crate) entries: Vec<ClosureDefuncCertEntry>,
}

/// Resolution tables for symbolic [`CapRef`]s during rewriting.
pub(crate) struct CapEnv {
    region_fwd: BTreeMap<RegionId, Vec<ValueId>>,
    gamma_extra: BTreeMap<NodeId, Vec<ValueId>>,
    helper_params: BTreeMap<FuncId, Vec<ValueId>>,
}

impl CapEnv {
    fn new() -> Self {
        Self {
            region_fwd: BTreeMap::new(),
            gamma_extra: BTreeMap::new(),
            helper_params: BTreeMap::new(),
        }
    }

    pub(crate) fn resolve(&self, cap: CapRef) -> Option<ValueId> {
        match cap {
            CapRef::Local(v) => Some(v),
            CapRef::Forwarded(owner_rid, idx) => self.region_fwd.get(&owner_rid)?.get(idx).copied(),
            CapRef::GammaExtra {
                gamma_nid,
                extra_idx,
            } => self.gamma_extra.get(&gamma_nid)?.get(extra_idx).copied(),
            CapRef::HelperParam(fid, idx) => self.helper_params.get(&fid)?.get(idx).copied(),
        }
    }

    pub(crate) fn resolve_all(&self, caps: &[CapRef]) -> Option<Vec<ValueId>> {
        caps.iter().map(|&c| self.resolve(c)).collect()
    }
}

/// Applies `plan` to `module` deterministically.
pub(crate) fn apply_closure_defunc(module: &mut ZirModule, plan: &DefuncPlan) -> RewriteOutput {
    let mut stats = ClosureDefuncStats::default();
    let spec_funcs = specialize_all_lambdas(module, plan, &mut stats);
    let mut env = CapEnv::new();

    allocate_helper_spec_params(module, &plan.helper_specs, &mut env, &mut stats);

    // Preorder: apply forwards and allocate Gamma extra outputs.
    for &rid in &plan.region_preorder {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if let Some(fwd) = plan.forwards.get(&nid) {
                apply_forward(module, fwd, &mut env, &mut stats);
            }
            if let Some(gplan) = plan.gamma_extras.get(&nid) {
                allocate_gamma_extra_outputs(module, rid, nid, gplan, &mut env);
            }
        }
    }

    // Postorder: populate Gamma branch results and patch specialized helper call sites.
    for (&gamma_nid, gplan) in &plan.gamma_extras {
        populate_gamma_branch_extras(module, gamma_nid, gplan, &env);
    }
    patch_helper_call_sites(module, &plan.helper_specs, &env);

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
                    && let Some(cap_vals) = env.resolve_all(captures)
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
            DevirtKind::Switch { tag, variants } => {
                if let Some(entry) =
                    rewrite_switch_apply(module, site.apply_nid, *tag, variants, &spec_funcs, &env)
                {
                    stats.switch_calls_devirtualized += 1;
                    entries.push(entry);
                }
            }
        }
    }

    // Prune dead closure captures, dead helper closure params, dead Lambdas, and dead factories.
    let in_crypto = compute_cryptosafe_regions(module);
    prune_dead_closures(
        module,
        &plan.factories,
        &plan.helper_specs,
        &in_crypto,
        &mut stats,
    );
    let mut batch = RewriteBatch::new(module, 0);
    if let Ok(compacted) = compact_module(module, &mut batch) {
        *module = compacted;
    }

    RewriteOutput { stats, entries }
}

fn allocate_helper_spec_params(
    module: &mut ZirModule,
    helper_specs: &BTreeMap<FuncId, HelperSpecPlan>,
    env: &mut CapEnv,
    stats: &mut ClosureDefuncStats,
) {
    for (&fid, hplan) in helper_specs {
        let mut added = Vec::with_capacity(hplan.cap_facts.len());
        for fact in &hplan.cap_facts {
            let idx = module
                .regions
                .get(hplan.body_rid)
                .map_or(0, |r| r.params.len() as u32);
            let pvid = alloc_value(
                module,
                hplan.body_rid,
                ValueOrigin::RegionParam {
                    region: hplan.body_rid,
                    index: idx,
                },
                None,
                fact.clone(),
            );
            if let Some(reg) = module.regions.get_mut(hplan.body_rid) {
                reg.params.push(pvid);
            }
            added.push(pvid);
        }
        stats.captures_unboxed += added.len();
        env.helper_params.insert(fid, added);
    }
}

fn patch_helper_call_sites(
    module: &mut ZirModule,
    helper_specs: &BTreeMap<FuncId, HelperSpecPlan>,
    env: &CapEnv,
) {
    for hplan in helper_specs.values() {
        for site in &hplan.call_sites {
            let Some(extra_vals) = env.resolve_all(&site.caps) else {
                continue;
            };
            let mut new_in = module.node_inputs(site.apply_nid).unwrap_or(&[]).to_vec();
            new_in.extend_from_slice(&extra_vals);
            let in_span = push_value_pool(module, &new_in);
            let _ = module
                .nodes
                .get_mut(site.apply_nid)
                .map(|n| n.inputs = in_span);
        }
    }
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

fn apply_forward(
    module: &mut ZirModule,
    fwd: &ForwardPlan,
    env: &mut CapEnv,
    stats: &mut ClosureDefuncStats,
) {
    let Some(resolved) = env.resolve_all(&fwd.caps) else {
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
        env.region_fwd.insert(crid, added_params);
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
    env: &mut CapEnv,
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
    env.gamma_extra.insert(gamma_nid, added);
}

fn populate_gamma_branch_extras(
    module: &mut ZirModule,
    gamma_nid: NodeId,
    gplan: &GammaExtraPlan,
    env: &CapEnv,
) {
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(gamma_nid).map(|n| n.kind) else {
        return;
    };
    let br_ids = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let span = module.node_span(gamma_nid).unwrap_or(Span::synthetic());

    for (b_idx, &br_rid) in br_ids.iter().enumerate() {
        let mut to_append = Vec::with_capacity(gplan.extra_facts.len());
        for (e_idx, fact) in gplan.extra_facts.iter().enumerate() {
            let val = if let Some(tags) = gplan.tag_slots.get(&e_idx) {
                emit_int_const(module, br_rid, tags.get(b_idx).copied().unwrap_or(0), span)
            } else if let Some(Some(cap_ref)) = gplan
                .branch_values
                .get(b_idx)
                .and_then(|row| row.get(e_idx).copied())
                && let Some(resolved) = env.resolve(cap_ref)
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
